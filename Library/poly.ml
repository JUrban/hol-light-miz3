(* ========================================================================= *)
(* Properties of real polynomials (not canonically represented).             *)
(* ========================================================================= *)

needs "Library/analysis.ml";;

prioritize_real();;

parse_as_infix("++",(16,"right"));;
parse_as_infix("**",(20,"right"));;
parse_as_infix("##",(20,"right"));;
parse_as_infix("divides",(14,"right"));;
parse_as_infix("exp",(22,"right"));;

do_list override_interface
  ["++",`poly_add:real list->real list->real list`;
   "**",`poly_mul:real list->real list->real list`;
   "##",`poly_cmul:real->real list->real list`;
   "neg",`poly_neg:real list->real list`;
   "exp",`poly_exp:real list -> num -> real list`;
   "diff",`poly_diff:real list->real list`];;

overload_interface ("divides",`poly_divides:real list->real list->bool`);;

(* ------------------------------------------------------------------------- *)
(* Application of polynomial as a real function.                             *)
(* ------------------------------------------------------------------------- *)

let poly = new_recursive_definition list_RECURSION
  `(poly [] x = &0) /\
   (poly (CONS h t) x = h + x * poly t x)`;;

let POLY_CONST = Miz3_inline.prove
 (`!c x. poly [c] x = c`,
  ("@binding:Library/poly.ml:33:4:POLY_CONST:0", {miz|!(c:real) (x:real).
    (poly:(real)list->real->real) [(c:real)] (x:real) = (c:real) [1]
proof
  !(c:real) (x:real).
      (real_add:real->real->real) (c:real)
      ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)0)) =
      (c:real) [2] by REAL_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly]),2;
|miz}));;

let POLY_X = Miz3_inline.prove
 (`!c x. poly [&0; &1] x = x`,
  ("@binding:Library/poly.ml:37:4:POLY_X:0", {miz|!(c:?173777) (x:real).
    (poly:(real)list->real->real)
    [(real_of_num:num->real)0; (real_of_num:num->real)1]
    (x:real) =
    (x:real) [1]
proof
  !(x:real).
      (real_add:real->real->real) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)0)))) =
      (x:real) [2] by REAL_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Arithmetic operations on polynomials.                                     *)
(* ------------------------------------------------------------------------- *)

let poly_add = new_recursive_definition list_RECURSION
  `([] ++ l2 = l2) /\
   ((CONS h t) ++ l2 =
        (if l2 = [] then CONS h t
                    else CONS (h + HD l2) (t ++ TL l2)))`;;

let poly_cmul = new_recursive_definition list_RECURSION
  `(c ## [] = []) /\
   (c ## (CONS h t) = CONS (c * h) (c ## t))`;;

let poly_neg = new_definition
  `neg = (##) (--(&1))`;;

let poly_mul = new_recursive_definition list_RECURSION
  `([] ** l2 = []) /\
   ((CONS h t) ** l2 =
       (if t = [] then h ## l2
                  else (h ## l2) ++ CONS (&0) (t ** l2)))`;;

let poly_exp = new_recursive_definition num_RECURSION
  `(p exp 0 = [&1]) /\
   (p exp (SUC n) = p ** p exp n)`;;

(* ------------------------------------------------------------------------- *)
(* Differentiation of polynomials (needs an auxiliary function).             *)
(* ------------------------------------------------------------------------- *)

let poly_diff_aux = new_recursive_definition list_RECURSION
  `(poly_diff_aux n [] = []) /\
   (poly_diff_aux n (CONS h t) = CONS (&n * h) (poly_diff_aux (SUC n) t))`;;

let poly_diff = new_definition
  `diff l = (if l = [] then [] else (poly_diff_aux 1 (TL l)))`;;

(* ------------------------------------------------------------------------- *)
(* Lengths.                                                                  *)
(* ------------------------------------------------------------------------- *)

let LENGTH_POLY_DIFF_AUX = Miz3_inline.prove
 (`!l n. LENGTH(poly_diff_aux n l) = LENGTH l`,
  ("@binding:Library/poly.ml:83:4:LENGTH_POLY_DIFF_AUX:0", {miz|!(l:(real)list) (n:num).
    (LENGTH:(real)list->num)
    ((poly_diff_aux:num->(real)list->(real)list) (n:num)
    (l:(real)list)) =
    (LENGTH:(real)list->num) (l:(real)list) [1]
proof
  !(n:num).
      (LENGTH:(real)list->num)
      ((poly_diff_aux:num->(real)list->(real)list) (n:num) []) =
      (LENGTH:(real)list->num) [] [2]
    by ASM_REWRITE_TAC [LENGTH; poly_diff_aux];
  !(h:real) (t:(real)list).
      (!(n:num).
           (LENGTH:(real)list->num)
           ((poly_diff_aux:num->(real)list->(real)list) (n:num)
           (t:(real)list)) =
           (LENGTH:(real)list->num) (t:(real)list))
      ==> (!(n:num).
               (LENGTH:(real)list->num)
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))) =
               (LENGTH:(real)list->num)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(n:num).
               (LENGTH:(real)list->num)
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               (t:(real)list)) =
               (LENGTH:(real)list->num) (t:(real)list) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LENGTH; poly_diff_aux]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LENGTH_POLY_DIFF = Miz3_inline.prove
 (`!l. LENGTH(poly_diff l) = PRE(LENGTH l)`,
  ("@binding:Library/poly.ml:87:4:LENGTH_POLY_DIFF:0", {miz|!(l:(real)list).
    (LENGTH:(real)list->num)
    ((poly_diff:(real)list->(real)list) (l:(real)list)) =
    (PRE:num->num) ((LENGTH:(real)list->num) (l:(real)list)) [1]
proof
  (LENGTH:(real)list->num) ((poly_diff:(real)list->(real)list) []) =
  (PRE:num->num) ((LENGTH:(real)list->num) []) [2]
    by SIMP_TAC [poly_diff; LENGTH; LENGTH_POLY_DIFF_AUX; NOT_CONS_NIL; TL; PRE];
  !(h:real) (t:(real)list).
      (LENGTH:(real)list->num)
      ((poly_diff:(real)list->(real)list) (t:(real)list)) =
      (PRE:num->num) ((LENGTH:(real)list->num) (t:(real)list))
      ==> (LENGTH:(real)list->num)
          ((poly_diff:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
          (PRE:num->num)
          ((LENGTH:(real)list->num)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume (LENGTH:(real)list->num)
           ((poly_diff:(real)list->(real)list) (t:(real)list)) =
           (PRE:num->num) ((LENGTH:(real)list->num) (t:(real)list)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [poly_diff; LENGTH; LENGTH_POLY_DIFF_AUX; NOT_CONS_NIL; TL; PRE]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful clausifications.                                                   *)
(* ------------------------------------------------------------------------- *)

let POLY_ADD_CLAUSES = Miz3_inline.prove
 (`([] ++ p2 = p2) /\
   (p1 ++ [] = p1) /\
   ((CONS h1 t1) ++ (CONS h2 t2) = CONS (h1 + h2) (t1 ++ t2))`,
  ("@binding:Library/poly.ml:96:4:POLY_ADD_CLAUSES:0", {miz|parameter p2 p1 t1 t2 be (real)list;
parameter h1 h2 be real;
(poly_add:(real)list->(real)list->(real)list) [] (p2:(real)list) =
(p2:(real)list) /\
(poly_add:(real)list->(real)list->(real)list) (p1:(real)list) [] =
(p1:(real)list) /\
(poly_add:(real)list->(real)list->(real)list)
((CONS:real->(real)list->(real)list) (h1:real) (t1:(real)list))
((CONS:real->(real)list->(real)list) (h2:real) (t2:(real)list)) =
(CONS:real->(real)list->(real)list)
((real_add:real->real->real) (h1:real) (h2:real))
((poly_add:(real)list->(real)list->(real)list) (t1:(real)list)
(t2:(real)list)) [1]
proof
  (poly_add:(real)list->(real)list->(real)list) [] [] = [] [2]
    by ASM_REWRITE_TAC [poly_add];
  !(h:real) (t:(real)list).
      (poly_add:(real)list->(real)list->(real)list) (t:(real)list) [] =
      (t:(real)list)
      ==> (poly_add:(real)list->(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
          [] =
          (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [3]
  proof
    let h be real;
    let t be (real)list;
    assume (poly_add:(real)list->(real)list->(real)list) (t:(real)list)
           [] =
           (t:(real)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [poly_add]),4;
  !(p1:(real)list).
      (poly_add:(real)list->(real)list->(real)list) (p1:(real)list) [] =
      (p1:(real)list) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  (poly_add:(real)list->(real)list->(real)list) (p1:(real)list) [] =
  (p1:(real)list) [6]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "p1:real list"), (parse_term "p1:real list"))),5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly_add; NOT_CONS_NIL; HD; TL]),6;
|miz}));;

let POLY_CMUL_CLAUSES = Miz3_inline.prove
 (`(c ## [] = []) /\
   (c ## (CONS h t) = CONS (c * h) (c ## t))`,
  ("@binding:Library/poly.ml:104:4:POLY_CMUL_CLAUSES:0", {miz|parameter h c be real;
parameter t be (real)list;
(poly_cmul:real->(real)list->(real)list) (c:real) [] = [] /\
(poly_cmul:real->(real)list->(real)list) (c:real)
((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
(CONS:real->(real)list->(real)list)
((real_mul:real->real->real) (c:real) (h:real))
((poly_cmul:real->(real)list->(real)list) (c:real) (t:(real)list)) [1] by REWRITE_TAC [poly_cmul];
|miz}));;

let POLY_NEG_CLAUSES = Miz3_inline.prove
 (`(neg [] = []) /\
   (neg (CONS h t) = CONS (--h) (neg t))`,
  ("@binding:Library/poly.ml:109:4:POLY_NEG_CLAUSES:0", {miz|parameter h be real;
parameter t be (real)list;
(poly_neg:(real)list->(real)list) [] = [] /\
(poly_neg:(real)list->(real)list)
((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
(CONS:real->(real)list->(real)list) ((real_neg:real->real) (h:real))
((poly_neg:(real)list->(real)list) (t:(real)list)) [1] by REWRITE_TAC [poly_neg; POLY_CMUL_CLAUSES; REAL_MUL_LNEG; REAL_MUL_LID];
|miz}));;

let POLY_MUL_CLAUSES = Miz3_inline.prove
 (`([] ** p2 = []) /\
   ([h1] ** p2 = h1 ## p2) /\
   ((CONS h1 (CONS k1 t1)) ** p2 = h1 ## p2 ++ CONS (&0) (CONS k1 t1 ** p2))`,
  ("@binding:Library/poly.ml:114:4:POLY_MUL_CLAUSES:0", {miz|parameter h1 k1 be real;
parameter t1 p2 be (real)list;
(poly_mul:(real)list->(real)list->(real)list) [] (p2:(real)list) = [] /\
(poly_mul:(real)list->(real)list->(real)list) [(h1:real)]
(p2:(real)list) =
(poly_cmul:real->(real)list->(real)list) (h1:real) (p2:(real)list) /\
(poly_mul:(real)list->(real)list->(real)list)
((CONS:real->(real)list->(real)list) (h1:real)
((CONS:real->(real)list->(real)list) (k1:real) (t1:(real)list)))
(p2:(real)list) =
(poly_add:(real)list->(real)list->(real)list)
((poly_cmul:real->(real)list->(real)list) (h1:real) (p2:(real)list))
((CONS:real->(real)list->(real)list) ((real_of_num:num->real)0)
((poly_mul:(real)list->(real)list->(real)list)
 ((CONS:real->(real)list->(real)list) (k1:real) (t1:(real)list))
(p2:(real)list))) [1] by REWRITE_TAC [poly_mul; NOT_CONS_NIL];
|miz}));;

let POLY_DIFF_CLAUSES = Miz3_inline.prove
 (`(diff [] = []) /\
   (diff [c] = []) /\
   (diff (CONS h t) = poly_diff_aux 1 t)`,
  ("@binding:Library/poly.ml:120:4:POLY_DIFF_CLAUSES:0", {miz|parameter c h be real;
parameter t be (real)list;
(poly_diff:(real)list->(real)list) [] = [] /\
(poly_diff:(real)list->(real)list) [(c:real)] = [] /\
(poly_diff:(real)list->(real)list)
((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
(poly_diff_aux:num->(real)list->(real)list) 1 (t:(real)list) [1] by REWRITE_TAC [poly_diff; NOT_CONS_NIL; HD; TL; poly_diff_aux];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Various natural consequences of syntactic definitions.                    *)
(* ------------------------------------------------------------------------- *)

let POLY_ADD = Miz3_inline.prove
 (`!p1 p2 x. poly (p1 ++ p2) x = poly p1 x + poly p2 x`,
  ("@binding:Library/poly.ml:130:4:POLY_ADD:0", {miz|!(p1:(real)list) (p2:(real)list) (x:real).
    (poly:(real)list->real->real)
    ((poly_add:(real)list->(real)list->(real)list) (p1:(real)list)
    (p2:(real)list))
    (x:real) =
    (real_add:real->real->real)
    ((poly:(real)list->real->real) (p1:(real)list) (x:real))
    ((poly:(real)list->real->real) (p2:(real)list) (x:real)) [1]
proof
  !(p2:(real)list) (x:real).
      (poly:(real)list->real->real)
      ((poly_add:(real)list->(real)list->(real)list) []
      (p2:(real)list))
      (x:real) =
      (real_add:real->real->real)
      ((poly:(real)list->real->real) [] (x:real))
      ((poly:(real)list->real->real) (p2:(real)list) (x:real)) [2]
    by REWRITE_TAC [poly_add; poly; REAL_ADD_LID];
  !(h:real) (t:(real)list).
      (!(p2:(real)list) (x:real).
           (poly:(real)list->real->real)
           ((poly_add:(real)list->(real)list->(real)list)
            (t:(real)list)
           (p2:(real)list))
           (x:real) =
           (real_add:real->real->real)
           ((poly:(real)list->real->real) (t:(real)list) (x:real))
           ((poly:(real)list->real->real) (p2:(real)list) (x:real)))
      ==> (!(p2:(real)list) (x:real).
               (poly:(real)list->real->real)
               ((poly_add:(real)list->(real)list->(real)list)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))
               (p2:(real)list))
               (x:real) =
               (real_add:real->real->real)
               ((poly:(real)list->real->real)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))
               (x:real))
               ((poly:(real)list->real->real) (p2:(real)list) (x:real))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(p2:(real)list) (x:real).
               (poly:(real)list->real->real)
               ((poly_add:(real)list->(real)list->(real)list)
                (t:(real)list)
               (p2:(real)list))
               (x:real) =
               (real_add:real->real->real)
               ((poly:(real)list->real->real) (t:(real)list) (x:real))
               ((poly:(real)list->real->real) (p2:(real)list) (x:real)) [4];
    (((!) :(real->bool)->bool)
    (\(x :real).
    ((((=) :real->real->bool)
      (((poly :(real)list->real->real)
        ((((COND :bool->(real)list->(real)list->(real)list)
           ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
            (NIL :(real)list)))
          (((CONS :real->(real)list->(real)list) (h :real))
           (t :(real)list)))
         (((CONS :real->(real)list->(real)list)
           (((real_add :real->real->real) (h :real))
            ((HD :(real)list->real) (NIL :(real)list))))
          (((poly_add :(real)list->(real)list->(real)list)
            (t :(real)list))
           ((TL :(real)list->(real)list) (NIL :(real)list))))))
       (x :real)))
     (((real_add :real->real->real)
       (((real_add :real->real->real) (h :real))
        (((real_mul :real->real->real) (x :real))
         (((poly :(real)list->real->real) (t :(real)list)) (x :real)))))
      (((poly :(real)list->real->real) (NIL :(real)list)) (x :real)))))) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [NOT_CONS_NIL; HD; TL; poly; REAL_ADD_RID]),4;
    !(h':real) (t':(real)list).
        (!(x:real).
             (poly:(real)list->real->real)
             (if (t':(real)list) = []
              then (CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)
              else (CONS:real->(real)list->(real)list)
                   ((real_add:real->real->real) (h:real)
                   ((HD:(real)list->real) (t':(real)list)))
                   ((poly_add:(real)list->(real)list->(real)list)
                    (t:(real)list)
                   ((TL:(real)list->(real)list) (t':(real)list))))
             (x:real) =
             (real_add:real->real->real)
             ((real_add:real->real->real) (h:real)
             ((real_mul:real->real->real) (x:real)
             ((poly:(real)list->real->real) (t:(real)list) (x:real))))
             ((poly:(real)list->real->real) (t':(real)list) (x:real)))
        ==> (!(x:real).
                 (poly:(real)list->real->real)
                 (if (CONS:real->(real)list->(real)list) (h':real)
                     (t':(real)list) =
                     []
                  then (CONS:real->(real)list->(real)list) (h:real)
                       (t:(real)list)
                  else (CONS:real->(real)list->(real)list)
                       ((real_add:real->real->real) (h:real)
                       ((HD:(real)list->real)
                       ((CONS:real->(real)list->(real)list) (h':real)
                       (t':(real)list))))
                       ((poly_add:(real)list->(real)list->(real)list)
                        (t:(real)list)
                       ((TL:(real)list->(real)list)
                       ((CONS:real->(real)list->(real)list) (h':real)
                       (t':(real)list)))))
                 (x:real) =
                 (real_add:real->real->real)
                 ((real_add:real->real->real) (h:real)
                 ((real_mul:real->real->real) (x:real)
                 ((poly:(real)list->real->real) (t:(real)list)
                 (x:real))))
                 ((poly:(real)list->real->real)
                  ((CONS:real->(real)list->(real)list) (h':real)
                  (t':(real)list))
                 (x:real))) [6]
    proof
      let h' be real;
      let t' be (real)list;
      assume !(x:real).
                 (poly:(real)list->real->real)
                 (if (t':(real)list) = []
                  then (CONS:real->(real)list->(real)list) (h:real)
                       (t:(real)list)
                  else (CONS:real->(real)list->(real)list)
                       ((real_add:real->real->real) (h:real)
                       ((HD:(real)list->real) (t':(real)list)))
                       ((poly_add:(real)list->(real)list->(real)list)
                        (t:(real)list)
                       ((TL:(real)list->(real)list) (t':(real)list))))
                 (x:real) =
                 (real_add:real->real->real)
                 ((real_add:real->real->real) (h:real)
                 ((real_mul:real->real->real) (x:real)
                 ((poly:(real)list->real->real) (t:(real)list)
                 (x:real))))
                 ((poly:(real)list->real->real) (t':(real)list)
                 (x:real)) [7];
      !(x:real).
          (real_add:real->real->real)
          ((real_add:real->real->real) (h:real) (h':real))
          ((real_mul:real->real->real) (x:real)
          ((real_add:real->real->real)
           ((poly:(real)list->real->real) (t:(real)list) (x:real))
          ((poly:(real)list->real->real) (t':(real)list) (x:real)))) =
          (real_add:real->real->real)
          ((real_add:real->real->real) (h:real)
          ((real_mul:real->real->real) (x:real)
          ((poly:(real)list->real->real) (t:(real)list) (x:real))))
          ((real_add:real->real->real) (h':real)
          ((real_mul:real->real->real) (x:real)
          ((poly:(real)list->real->real) (t':(real)list) (x:real)))) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [NOT_CONS_NIL; HD; TL; poly; REAL_ADD_RID]),4,7,8;
    !(p2:(real)list) (x:real).
        (poly:(real)list->real->real)
        (if (p2:(real)list) = []
         then (CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list)
         else (CONS:real->(real)list->(real)list)
              ((real_add:real->real->real) (h:real)
              ((HD:(real)list->real) (p2:(real)list)))
              ((poly_add:(real)list->(real)list->(real)list)
               (t:(real)list)
              ((TL:(real)list->(real)list) (p2:(real)list))))
        (x:real) =
        (real_add:real->real->real)
        ((real_add:real->real->real) (h:real)
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real) (t:(real)list) (x:real))))
        ((poly:(real)list->real->real) (p2:(real)list) (x:real)) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly_add; poly; REAL_ADD_LID]),4,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let POLY_CMUL = Miz3_inline.prove
 (`!p c x. poly (c ## p) x = c * poly p x`,
  ("@binding:Library/poly.ml:137:4:POLY_CMUL:0", {miz|!(p:(real)list) (c:real) (x:real).
    (poly:(real)list->real->real)
    ((poly_cmul:real->(real)list->(real)list) (c:real) (p:(real)list))
    (x:real) =
    (real_mul:real->real->real) (c:real)
    ((poly:(real)list->real->real) (p:(real)list) (x:real)) [1]
proof
  !(c:real).
      (real_of_num:num->real)0 =
      (real_mul:real->real->real) (c:real) ((real_of_num:num->real)0) [2]
    by REAL_ARITH_TAC;
  !(c:real) (x:real).
      (poly:(real)list->real->real)
      ((poly_cmul:real->(real)list->(real)list) (c:real) [])
      (x:real) =
      (real_mul:real->real->real) (c:real)
      ((poly:(real)list->real->real) [] (x:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [poly; poly_cmul]),2;
  !(h:real) (t:(real)list).
      (!(c:real) (x:real).
           (poly:(real)list->real->real)
           ((poly_cmul:real->(real)list->(real)list) (c:real)
           (t:(real)list))
           (x:real) =
           (real_mul:real->real->real) (c:real)
           ((poly:(real)list->real->real) (t:(real)list) (x:real)))
      ==> (!(c:real) (x:real).
               (poly:(real)list->real->real)
               ((poly_cmul:real->(real)list->(real)list) (c:real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))
               (x:real) =
               (real_mul:real->real->real) (c:real)
               ((poly:(real)list->real->real)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))
               (x:real))) [4]
  proof
    let h be real;
    let t be (real)list;
    assume !(c:real) (x:real).
               (poly:(real)list->real->real)
               ((poly_cmul:real->(real)list->(real)list) (c:real)
               (t:(real)list))
               (x:real) =
               (real_mul:real->real->real) (c:real)
               ((poly:(real)list->real->real) (t:(real)list) (x:real)) [5];
    !(c:real) (x:real).
        (real_add:real->real->real)
        ((real_mul:real->real->real) (c:real) (h:real))
        ((real_mul:real->real->real) (x:real)
        ((real_mul:real->real->real) (c:real)
        ((poly:(real)list->real->real) (t:(real)list) (x:real)))) =
        (real_mul:real->real->real) (c:real)
        ((real_add:real->real->real) (h:real)
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real) (t:(real)list) (x:real)))) [6]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [poly; poly_cmul]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
|miz}));;

let POLY_NEG = Miz3_inline.prove
 (`!p x. poly (neg p) x = --(poly p x)`,
  ("@binding:Library/poly.ml:142:4:POLY_NEG:0", {miz|!(p:(real)list) (x:real).
    (poly:(real)list->real->real)
    ((poly_neg:(real)list->(real)list) (p:(real)list))
    (x:real) =
    (real_neg:real->real)
    ((poly:(real)list->real->real) (p:(real)list) (x:real)) [1]
proof
  !(p:(real)list) (x:real).
      (real_mul:real->real->real)
      ((real_neg:real->real) ((real_of_num:num->real)1))
      ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
      (real_neg:real->real)
      ((poly:(real)list->real->real) (p:(real)list) (x:real)) [2]
    by REAL_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly_neg; POLY_CMUL]),2;
|miz}));;

let POLY_MUL = Miz3_inline.prove
 (`!x p1 p2. poly (p1 ** p2) x = poly p1 x * poly p2 x`,
  ("@binding:Library/poly.ml:147:4:POLY_MUL:0", {miz|!(x:real) (p1:(real)list) (p2:(real)list).
    (poly:(real)list->real->real)
    ((poly_mul:(real)list->(real)list->(real)list) (p1:(real)list)
    (p2:(real)list))
    (x:real) =
    (real_mul:real->real->real)
    ((poly:(real)list->real->real) (p1:(real)list) (x:real))
    ((poly:(real)list->real->real) (p2:(real)list) (x:real)) [1]
proof
  let x be real;
  !(p2:(real)list).
      (poly:(real)list->real->real)
      ((poly_mul:(real)list->(real)list->(real)list) []
      (p2:(real)list))
      (x:real) =
      (real_mul:real->real->real)
      ((poly:(real)list->real->real) [] (x:real))
      ((poly:(real)list->real->real) (p2:(real)list) (x:real)) [2]
    by REWRITE_TAC [poly_mul; poly; REAL_MUL_LZERO; POLY_CMUL; POLY_ADD];
  !(h:real) (t:(real)list).
      (!(p2:(real)list).
           (poly:(real)list->real->real)
           ((poly_mul:(real)list->(real)list->(real)list)
            (t:(real)list)
           (p2:(real)list))
           (x:real) =
           (real_mul:real->real->real)
           ((poly:(real)list->real->real) (t:(real)list) (x:real))
           ((poly:(real)list->real->real) (p2:(real)list) (x:real)))
      ==> (!(p2:(real)list).
               (poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))
               (p2:(real)list))
               (x:real) =
               (real_mul:real->real->real)
               ((poly:(real)list->real->real)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))
               (x:real))
               ((poly:(real)list->real->real) (p2:(real)list) (x:real))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(p2:(real)list).
               (poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                (t:(real)list)
               (p2:(real)list))
               (x:real) =
               (real_mul:real->real->real)
               ((poly:(real)list->real->real) (t:(real)list) (x:real))
               ((poly:(real)list->real->real) (p2:(real)list) (x:real)) [4];
    (((!) :(real->bool)->bool)
    (\(h :real).
    (((!) :((real)list->bool)->bool)
    (\(p2 :(real)list).
    ((((=) :real->real->bool)
    (((poly :(real)list->real->real)
    ((((COND :bool->(real)list->(real)list->(real)list)
     ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
      (NIL :(real)list)))
    (((poly_cmul :real->(real)list->(real)list) (h :real))
     (p2 :(real)list)))
    (((poly_add :(real)list->(real)list->(real)list)
     (((poly_cmul :real->(real)list->(real)list) (h :real))
      (p2 :(real)list)))
    (((CONS :real->(real)list->(real)list)
      ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
     (((poly_mul :(real)list->(real)list->(real)list)
       (NIL :(real)list)) (p2 :(real)list)))))) (x :real)))
    (((real_mul :real->real->real)
    (((real_add :real->real->real) (h :real))
    (((real_mul :real->real->real) (x :real))
    (((poly :(real)list->real->real) (NIL :(real)list)) (x :real)))))
    (((poly :(real)list->real->real) (p2 :(real)list)) (x :real)))))))) [5] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC
  [poly_mul;
  POLY_CMUL;
  POLY_ADD;
  poly;
  POLY_CMUL;
  REAL_MUL_RZERO;
  REAL_ADD_RID;
  NOT_CONS_NIL]),4;
    !(h:real) (t':(real)list).
        (!(h:real) (p2:(real)list).
             (poly:(real)list->real->real)
             (if (t':(real)list) = []
              then (poly_cmul:real->(real)list->(real)list) (h:real)
                   (p2:(real)list)
              else (poly_add:(real)list->(real)list->(real)list)
                   ((poly_cmul:real->(real)list->(real)list) (h:real)
                   (p2:(real)list))
                   ((CONS:real->(real)list->(real)list)
                    ((real_of_num:num->real)0)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    (t':(real)list)
                   (p2:(real)list))))
             (x:real) =
             (real_mul:real->real->real)
             ((real_add:real->real->real) (h:real)
             ((real_mul:real->real->real) (x:real)
             ((poly:(real)list->real->real) (t':(real)list) (x:real))))
             ((poly:(real)list->real->real) (p2:(real)list) (x:real)))
        ==> (!(h':real) (p2:(real)list).
                 (poly:(real)list->real->real)
                 (if (CONS:real->(real)list->(real)list) (h:real)
                     (t':(real)list) =
                     []
                  then (poly_cmul:real->(real)list->(real)list)
                       (h':real)
                       (p2:(real)list)
                  else (poly_add:(real)list->(real)list->(real)list)
                       ((poly_cmul:real->(real)list->(real)list)
                        (h':real)
                       (p2:(real)list))
                       ((CONS:real->(real)list->(real)list)
                        ((real_of_num:num->real)0)
                       ((poly_mul:(real)list->(real)list->(real)list)
                        ((CONS:real->(real)list->(real)list) (h:real)
                        (t':(real)list))
                       (p2:(real)list))))
                 (x:real) =
                 (real_mul:real->real->real)
                 ((real_add:real->real->real) (h':real)
                 ((real_mul:real->real->real) (x:real)
                 ((poly:(real)list->real->real)
                  ((CONS:real->(real)list->(real)list) (h:real)
                  (t':(real)list))
                 (x:real))))
                 ((poly:(real)list->real->real) (p2:(real)list)
                 (x:real))) [6]
    proof
      let h be real;
      let t' be (real)list;
      assume !(h:real) (p2:(real)list).
                 (poly:(real)list->real->real)
                 (if (t':(real)list) = []
                  then (poly_cmul:real->(real)list->(real)list)
                       (h:real)
                       (p2:(real)list)
                  else (poly_add:(real)list->(real)list->(real)list)
                       ((poly_cmul:real->(real)list->(real)list)
                        (h:real)
                       (p2:(real)list))
                       ((CONS:real->(real)list->(real)list)
                        ((real_of_num:num->real)0)
                       ((poly_mul:(real)list->(real)list->(real)list)
                        (t':(real)list)
                       (p2:(real)list))))
                 (x:real) =
                 (real_mul:real->real->real)
                 ((real_add:real->real->real) (h:real)
                 ((real_mul:real->real->real) (x:real)
                 ((poly:(real)list->real->real) (t':(real)list)
                 (x:real))))
                 ((poly:(real)list->real->real) (p2:(real)list)
                 (x:real)) [7];
      !(h':real) (p2:(real)list).
          (real_add:real->real->real)
          ((real_mul:real->real->real) (h':real)
          ((poly:(real)list->real->real) (p2:(real)list) (x:real)))
          ((real_add:real->real->real) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real)
          ((real_mul:real->real->real)
           ((real_add:real->real->real) (h:real)
           ((real_mul:real->real->real) (x:real)
           ((poly:(real)list->real->real) (t':(real)list) (x:real))))
          ((poly:(real)list->real->real) (p2:(real)list) (x:real))))) =
          (real_mul:real->real->real)
          ((real_add:real->real->real) (h':real)
          ((real_mul:real->real->real) (x:real)
          ((real_add:real->real->real) (h:real)
          ((real_mul:real->real->real) (x:real)
          ((poly:(real)list->real->real) (t':(real)list) (x:real))))))
          ((poly:(real)list->real->real) (p2:(real)list) (x:real)) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,7;
      !(h':real) (p2:(real)list).
          (real_add:real->real->real)
          ((real_mul:real->real->real) (h':real)
          ((poly:(real)list->real->real) (p2:(real)list) (x:real)))
          ((real_add:real->real->real) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real)
          ((poly:(real)list->real->real)
           (if (t':(real)list) = []
            then (poly_cmul:real->(real)list->(real)list) (h:real)
                 (p2:(real)list)
            else (poly_add:(real)list->(real)list->(real)list)
                 ((poly_cmul:real->(real)list->(real)list) (h:real)
                 (p2:(real)list))
                 ((CONS:real->(real)list->(real)list)
                  ((real_of_num:num->real)0)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  (t':(real)list)
                 (p2:(real)list))))
          (x:real)))) =
          (real_mul:real->real->real)
          ((real_add:real->real->real) (h':real)
          ((real_mul:real->real->real) (x:real)
          ((real_add:real->real->real) (h:real)
          ((real_mul:real->real->real) (x:real)
          ((poly:(real)list->real->real) (t':(real)list) (x:real))))))
          ((poly:(real)list->real->real) (p2:(real)list) (x:real)) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [POLY_ADD; POLY_CMUL; poly]),4,7,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [poly_mul;
  POLY_CMUL;
  POLY_ADD;
  poly;
  POLY_CMUL;
  REAL_MUL_RZERO;
  REAL_ADD_RID;
  NOT_CONS_NIL]),4,7,9;
    !(t:(real)list) (h:real) (p2:(real)list).
        (poly:(real)list->real->real)
        (if (t:(real)list) = []
         then (poly_cmul:real->(real)list->(real)list) (h:real)
              (p2:(real)list)
         else (poly_add:(real)list->(real)list->(real)list)
              ((poly_cmul:real->(real)list->(real)list) (h:real)
              (p2:(real)list))
              ((CONS:real->(real)list->(real)list)
               ((real_of_num:num->real)0)
              ((poly_mul:(real)list->(real)list->(real)list)
               (t:(real)list)
              (p2:(real)list))))
        (x:real) =
        (real_mul:real->real->real)
        ((real_add:real->real->real) (h:real)
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real) (t:(real)list) (x:real))))
        ((poly:(real)list->real->real) (p2:(real)list) (x:real)) [10]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
    !(h:real) (p2:(real)list).
        (poly:(real)list->real->real)
        (if (t:(real)list) = []
         then (poly_cmul:real->(real)list->(real)list) (h:real)
              (p2:(real)list)
         else (poly_add:(real)list->(real)list->(real)list)
              ((poly_cmul:real->(real)list->(real)list) (h:real)
              (p2:(real)list))
              ((CONS:real->(real)list->(real)list)
               ((real_of_num:num->real)0)
              ((poly_mul:(real)list->(real)list->(real)list)
               (t:(real)list)
              (p2:(real)list))))
        (x:real) =
        (real_mul:real->real->real)
        ((real_add:real->real->real) (h:real)
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real) (t:(real)list) (x:real))))
        ((poly:(real)list->real->real) (p2:(real)list) (x:real)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "t:real list"), (parse_term "t:real list"))),4,10;
    !(p2:(real)list).
        (poly:(real)list->real->real)
        (if (t:(real)list) = []
         then (poly_cmul:real->(real)list->(real)list) (h:real)
              (p2:(real)list)
         else (poly_add:(real)list->(real)list->(real)list)
              ((poly_cmul:real->(real)list->(real)list) (h:real)
              (p2:(real)list))
              ((CONS:real->(real)list->(real)list)
               ((real_of_num:num->real)0)
              ((poly_mul:(real)list->(real)list->(real)list)
               (t:(real)list)
              (p2:(real)list))))
        (x:real) =
        (real_mul:real->real->real)
        ((real_add:real->real->real) (h:real)
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real) (t:(real)list) (x:real))))
        ((poly:(real)list->real->real) (p2:(real)list) (x:real)) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "h:real"), (parse_term "h:real"))),4,11;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly_mul; poly; REAL_MUL_LZERO; POLY_CMUL; POLY_ADD]),4,12;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let POLY_EXP = Miz3_inline.prove
 (`!p n x. poly (p exp n) x = (poly p x) pow n`,
  ("@binding:Library/poly.ml:159:4:POLY_EXP:0", {miz|!(p:(real)list) (n:num) (x:real).
    (poly:(real)list->real->real)
    ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num))
    (x:real) =
    (real_pow:real->num->real)
    ((poly:(real)list->real->real) (p:(real)list) (x:real))
    (n:num) [1]
proof
  let p be (real)list;
  !(x:real).
      (real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)0)) =
      (real_of_num:num->real)1 [2] by REAL_ARITH_TAC;
  !(x:real).
      (poly:(real)list->real->real) [(real_of_num:num->real)1] (x:real) =
      (real_of_num:num->real)1 [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly]),2;
  !(x:real).
      (poly:(real)list->real->real)
      ((poly_exp:(real)list->num->(real)list) (p:(real)list) 0)
      (x:real) =
      (real_pow:real->num->real)
      ((poly:(real)list->real->real) (p:(real)list) (x:real))
      0 [4]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [poly_exp; real_pow; POLY_MUL]),3;
  !(n:num).
      (!(x:real).
           (poly:(real)list->real->real)
           ((poly_exp:(real)list->num->(real)list) (p:(real)list)
           (n:num))
           (x:real) =
           (real_pow:real->num->real)
           ((poly:(real)list->real->real) (p:(real)list) (x:real))
           (n:num))
      ==> (!(x:real).
               (poly:(real)list->real->real)
               ((poly_exp:(real)list->num->(real)list) (p:(real)list)
               ((SUC:num->num) (n:num)))
               (x:real) =
               (real_pow:real->num->real)
               ((poly:(real)list->real->real) (p:(real)list) (x:real))
               ((SUC:num->num) (n:num))) [5]
  proof
    let n be num;
    assume !(x:real).
               (poly:(real)list->real->real)
               ((poly_exp:(real)list->num->(real)list) (p:(real)list)
               (n:num))
               (x:real) =
               (real_pow:real->num->real)
               ((poly:(real)list->real->real) (p:(real)list) (x:real))
               (n:num) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [poly_exp; real_pow; POLY_MUL]),6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The derivative is a bit more complicated.                                 *)
(* ------------------------------------------------------------------------- *)

let POLY_DIFF_LEMMA = Miz3_inline.prove
 (`!l n x. ((\x. (x pow (SUC n)) * poly l x) diffl
                   ((x pow n) * poly (poly_diff_aux (SUC n) l) x))(x)`,
  ("@binding:Library/poly.ml:169:4:POLY_DIFF_LEMMA:0", {miz|!(l:(real)list) (n:num) (x:real).
    ((\(x:real).
          (real_mul:real->real->real)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (n:num)))
          ((poly:(real)list->real->real) (l:(real)list) (x:real))) diffl
     (real_mul:real->real->real)
     ((real_pow:real->num->real) (x:real) (n:num))
     ((poly:(real)list->real->real)
      ((poly_diff_aux:num->(real)list->(real)list)
       ((SUC:num->num) (n:num))
      (l:(real)list))
     (x:real)))
    (x:real) [1]
proof
  !(n:num) (x:real).
      ((\(x:real).
            (real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (n:num)))
            ((poly:(real)list->real->real) [] (x:real))) diffl
       (real_mul:real->real->real)
       ((real_pow:real->num->real) (x:real) (n:num))
       ((poly:(real)list->real->real)
        ((poly_diff_aux:num->(real)list->(real)list)
         ((SUC:num->num) (n:num))
        [])
       (x:real)))
      (x:real) [2]
    by REWRITE_TAC [poly; poly_diff_aux; REAL_MUL_RZERO; DIFF_CONST];
  !(h:real) (t:(real)list).
      (!(n:num) (x:real).
           ((\(x:real).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((SUC:num->num) (n:num)))
                 ((poly:(real)list->real->real) (t:(real)list)
                 (x:real))) diffl
            (real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (n:num))
            ((poly:(real)list->real->real)
             ((poly_diff_aux:num->(real)list->(real)list)
              ((SUC:num->num) (n:num))
             (t:(real)list))
            (x:real)))
           (x:real))
      ==> (!(n:num) (x:real).
               ((\(x:real).
                     (real_mul:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     ((SUC:num->num) (n:num)))
                     ((poly:(real)list->real->real)
                      ((CONS:real->(real)list->(real)list) (h:real)
                      (t:(real)list))
                     (x:real))) diffl
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (x:real) (n:num))
                ((poly:(real)list->real->real)
                 ((poly_diff_aux:num->(real)list->(real)list)
                  ((SUC:num->num) (n:num))
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list)))
                (x:real)))
               (x:real)) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(n:num) (x:real).
               ((\(x:real).
                     (real_mul:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     ((SUC:num->num) (n:num)))
                     ((poly:(real)list->real->real) (t:(real)list)
                     (x:real))) diffl
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (x:real) (n:num))
                ((poly:(real)list->real->real)
                 ((poly_diff_aux:num->(real)list->(real)list)
                  ((SUC:num->num) (n:num))
                 (t:(real)list))
                (x:real)))
               (x:real) [4];
    !(n:num) (x:real).
        ((\(x:real).
              (real_mul:real->real->real)
              ((real_pow:real->num->real) (x:real)
              ((SUC:num->num) (n:num)))
              ((real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real))))) diffl
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (n:num))
         ((real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((SUC:num->num) (n:num)))
          (h:real))
         ((real_mul:real->real->real) (x:real)
         ((poly:(real)list->real->real)
          ((poly_diff_aux:num->(real)list->(real)list)
           ((SUC:num->num) ((SUC:num->num) (n:num)))
          (t:(real)list))
         (x:real)))))
        (x:real) [5]
    proof
      let n be num;
      let x be real;
      (!(x:real).
           ((\(x:real).
                 (real_pow:real->num->real) (x:real)
                 ((SUC:num->num) (n:num))) diffl
            (real_mul:real->real->real)
            ((real_of_num:num->real)((SUC:num->num) (n:num)))
            ((real_pow:real->num->real) (x:real) (n:num)))
           (x:real))
      ==> ((\(x:real).
                (real_pow:real->num->real) (x:real)
                ((SUC:num->num) (n:num))) diffl
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) (n:num))
           ((real_of_num:num->real)((SUC:num->num) (n:num))))
          (x:real) [6]
        from DISCH_THEN ((o) MATCH_ACCEPT_TAC (ONCE_REWRITE_RULE [REAL_MUL_SYM]));
      (!(x:real).
           ((\(x:real).
                 (real_pow:real->num->real) (x:real)
                 ((SUC:num->num) (n:num))) diffl
            (real_mul:real->real->real)
            ((real_of_num:num->real)((SUC:num->num) (n:num)))
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (n:num) - 1)))
           (x:real))
      ==> ((\(x:real).
                (real_pow:real->num->real) (x:real)
                ((SUC:num->num) (n:num))) diffl
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) (n:num))
           ((real_of_num:num->real)((SUC:num->num) (n:num))))
          (x:real) [7]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUC_SUB1]),6;
      ((\(x:real).
            (real_pow:real->num->real) (x:real)
            ((SUC:num->num) (n:num))) diffl
       (real_mul:real->real->real)
       ((real_pow:real->num->real) (x:real) (n:num))
       ((real_of_num:num->real)((SUC:num->num) (n:num))))
      (x:real) [8]
        by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "SUC n") DIFF_POW)),7;
      (!(c:real) (l:real) (x:real).
           ((\(x:real).
                 (real_pow:real->num->real) (x:real)
                 ((SUC:num->num) (n:num))) diffl
            (l:real))
           (x:real)
           ==> ((\(x:real).
                     (real_mul:real->real->real) (c:real)
                     ((real_pow:real->num->real) (x:real)
                     ((SUC:num->num) (n:num)))) diffl
                (real_mul:real->real->real) (c:real) (l:real))
               (x:real))
      ==> ((\(x:real).
                (real_mul:real->real->real) (h:real)
                ((real_pow:real->num->real) (x:real)
                ((SUC:num->num) (n:num)))) diffl
           (real_mul:real->real->real) (h:real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (n:num))
           ((real_of_num:num->real)((SUC:num->num) (n:num)))))
          (x:real) [9]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN MATCH_MP_TAC),8;
      (!(c:real) (l:real) (x:real).
           ((\(x:real).
                 (real_pow:real->num->real) (x:real)
                 ((SUC:num->num) (n:num))) diffl
            (l:real))
           (x:real)
           ==> ((\(x:real).
                     (real_mul:real->real->real) (c:real)
                     ((\(x:real).
                           (real_pow:real->num->real) (x:real)
                           ((SUC:num->num) (n:num)))
                     (x:real))) diffl
                (real_mul:real->real->real) (c:real) (l:real))
               (x:real))
      ==> ((\(x:real).
                (real_mul:real->real->real) (h:real)
                ((real_pow:real->num->real) (x:real)
                ((SUC:num->num) (n:num)))) diffl
           (real_mul:real->real->real) (h:real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (n:num))
           ((real_of_num:num->real)((SUC:num->num) (n:num)))))
          (x:real) [10]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (BETA_TAC)),9;
      ((\(x:real).
            (real_mul:real->real->real) (h:real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (n:num)))) diffl
       (real_mul:real->real->real) (h:real)
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) (x:real) (n:num))
       ((real_of_num:num->real)((SUC:num->num) (n:num)))))
      (x:real) [11]
        by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "\\x. x pow (SUC n)") DIFF_CMUL)),10;
      ((\(x:real).
            (real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (n:num)))
            (h:real)) diffl
       (real_mul:real->real->real)
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) (x:real) (n:num))
       ((real_of_num:num->real)((SUC:num->num) (n:num))))
       (h:real))
      (x:real) [12]
        by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),11;
      ((\(x:real).
            (real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (n:num)))
            (h:real)) diffl
       (real_mul:real->real->real)
       ((real_pow:real->num->real) (x:real) (n:num))
       ((real_mul:real->real->real)
        ((real_of_num:num->real)((SUC:num->num) (n:num)))
       (h:real)))
      (x:real) [13]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_ASSOC]),12;
      ((\(x:real).
            (real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real)
             ((SUC:num->num) (n:num)))
            (h:real))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real)
             ((SUC:num->num) ((SUC:num->num) (n:num))))
            ((poly:(real)list->real->real) (t:(real)list) (x:real)))) diffl
       (real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) (x:real) (n:num))
       ((real_mul:real->real->real)
        ((real_of_num:num->real)((SUC:num->num) (n:num)))
       (h:real)))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) (x:real) ((SUC:num->num) (n:num)))
       ((poly:(real)list->real->real)
        ((poly_diff_aux:num->(real)list->(real)list)
         ((SUC:num->num) ((SUC:num->num) (n:num)))
        (t:(real)list))
       (x:real))))
      (x:real)
      ==> ((\(x:real).
                (real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((SUC:num->num) (n:num)))
                (h:real))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((SUC:num->num) ((SUC:num->num) (n:num))))
                ((poly:(real)list->real->real) (t:(real)list) (x:real)))) diffl
           (real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real) (n:num))
            ((real_of_num:num->real)((SUC:num->num) (n:num))))
           (h:real))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (n:num)))
           ((poly:(real)list->real->real)
            ((poly_diff_aux:num->(real)list->(real)list)
             ((SUC:num->num) ((SUC:num->num) (n:num)))
            (t:(real)list))
           (x:real))))
          (x:real) [14] from REWRITE_TAC [REAL_MUL_ASSOC];
      ((\(x:real).
            (real_add:real->real->real)
            ((\(x:real).
                  (real_mul:real->real->real)
                  ((real_pow:real->num->real) (x:real)
                  ((SUC:num->num) (n:num)))
                  (h:real))
            (x:real))
            ((\(x:real).
                  (real_mul:real->real->real)
                  ((real_pow:real->num->real) (x:real)
                  ((SUC:num->num) ((SUC:num->num) (n:num))))
                  ((poly:(real)list->real->real) (t:(real)list)
                  (x:real)))
            (x:real))) diffl
       (real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) (x:real) (n:num))
       ((real_mul:real->real->real)
        ((real_of_num:num->real)((SUC:num->num) (n:num)))
       (h:real)))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) (x:real) ((SUC:num->num) (n:num)))
       ((poly:(real)list->real->real)
        ((poly_diff_aux:num->(real)list->(real)list)
         ((SUC:num->num) ((SUC:num->num) (n:num)))
        (t:(real)list))
       (x:real))))
      (x:real)
      ==> ((\(x:real).
                (real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((SUC:num->num) (n:num)))
                (h:real))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((SUC:num->num) ((SUC:num->num) (n:num))))
                ((poly:(real)list->real->real) (t:(real)list) (x:real)))) diffl
           (real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real) (n:num))
            ((real_of_num:num->real)((SUC:num->num) (n:num))))
           (h:real))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (n:num)))
           ((poly:(real)list->real->real)
            ((poly_diff_aux:num->(real)list->(real)list)
             ((SUC:num->num) ((SUC:num->num) (n:num)))
            (t:(real)list))
           (x:real))))
          (x:real) [15]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (BETA_TAC)),14;
      ((\(x:real).
            (real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (n:num)))
            (h:real)) diffl
       (real_mul:real->real->real)
       ((real_pow:real->num->real) (x:real) (n:num))
       ((real_mul:real->real->real)
        ((real_of_num:num->real)((SUC:num->num) (n:num)))
       (h:real)))
      (x:real) /\
      ((\(x:real).
            (real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) ((SUC:num->num) (n:num))))
            ((poly:(real)list->real->real) (t:(real)list) (x:real))) diffl
       (real_mul:real->real->real)
       ((real_pow:real->num->real) (x:real) ((SUC:num->num) (n:num)))
       ((poly:(real)list->real->real)
        ((poly_diff_aux:num->(real)list->(real)list)
         ((SUC:num->num) ((SUC:num->num) (n:num)))
        (t:(real)list))
       (x:real)))
      (x:real)
      ==> ((\(x:real).
                (real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((SUC:num->num) (n:num)))
                (h:real))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((SUC:num->num) ((SUC:num->num) (n:num))))
                ((poly:(real)list->real->real) (t:(real)list) (x:real)))) diffl
           (real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real) (n:num))
            ((real_of_num:num->real)((SUC:num->num) (n:num))))
           (h:real))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (n:num)))
           ((poly:(real)list->real->real)
            ((poly_diff_aux:num->(real)list->(real)list)
             ((SUC:num->num) ((SUC:num->num) (n:num)))
            (t:(real)list))
           (x:real))))
          (x:real) [16]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_ADD))),15;
      ((\(x:real).
            (real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) ((SUC:num->num) (n:num))))
            ((poly:(real)list->real->real) (t:(real)list) (x:real))) diffl
       (real_mul:real->real->real)
       ((real_pow:real->num->real) (x:real) ((SUC:num->num) (n:num)))
       ((poly:(real)list->real->real)
        ((poly_diff_aux:num->(real)list->(real)list)
         ((SUC:num->num) ((SUC:num->num) (n:num)))
        (t:(real)list))
       (x:real)))
      (x:real)
      ==> ((\(x:real).
                (real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((SUC:num->num) (n:num)))
                (h:real))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((SUC:num->num) ((SUC:num->num) (n:num))))
                ((poly:(real)list->real->real) (t:(real)list) (x:real)))) diffl
           (real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real) (n:num))
            ((real_of_num:num->real)((SUC:num->num) (n:num))))
           (h:real))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (n:num)))
           ((poly:(real)list->real->real)
            ((poly_diff_aux:num->(real)list->(real)list)
             ((SUC:num->num) ((SUC:num->num) (n:num)))
            (t:(real)list))
           (x:real))))
          (x:real) [17] by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "(((\\x. (x pow (SUC n)) * h)) diffl\n                        ((x pow n) * &(SUC n) * h))(x)")
  (fun th -> DISCH_THEN ((o) MP_TAC (CONJ th)))),13,16;
      ((\(x:real).
            (real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real)
             ((SUC:num->num) (n:num)))
            (h:real))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real)
             ((SUC:num->num) ((SUC:num->num) (n:num))))
            ((poly:(real)list->real->real) (t:(real)list) (x:real)))) diffl
       (real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (n:num))
        ((real_of_num:num->real)((SUC:num->num) (n:num))))
       (h:real))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) (x:real) ((SUC:num->num) (n:num)))
       ((poly:(real)list->real->real)
        ((poly_diff_aux:num->(real)list->(real)list)
         ((SUC:num->num) ((SUC:num->num) (n:num)))
        (t:(real)list))
       (x:real))))
      (x:real) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (SPECL [parse_term "SUC n"; parse_term "x:real"]))),4,17;
      ((\(x:real).
            (real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real)
             ((SUC:num->num) (n:num)))
            (h:real))
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) (x:real)
              ((SUC:num->num) (n:num)))
             (x:real))
            ((poly:(real)list->real->real) (t:(real)list) (x:real)))) diffl
       (real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (n:num))
        ((real_of_num:num->real)((SUC:num->num) (n:num))))
       (h:real))
       ((real_mul:real->real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (n:num))
        (x:real))
       ((poly:(real)list->real->real)
        ((poly_diff_aux:num->(real)list->(real)list)
         ((SUC:num->num) ((SUC:num->num) (n:num)))
        (t:(real)list))
       (x:real))))
      (x:real) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM (ONCE_REWRITE_RULE [REAL_MUL_SYM] (CONJUNCT2 pow))]),4,18;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_LDISTRIB; REAL_MUL_ASSOC]),4,19;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly; poly_diff_aux; REAL_MUL_RZERO; DIFF_CONST]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let POLY_DIFF = Miz3_inline.prove
 (`!l x. ((\x. poly l x) diffl (poly (diff l) x))(x)`,
  ("@binding:Library/poly.ml:189:4:POLY_DIFF:0", {miz|!(l:(real)list) (x:real).
    ((\(x:real). (poly:(real)list->real->real) (l:(real)list) (x:real)) diffl
     (poly:(real)list->real->real)
     ((poly_diff:(real)list->(real)list) (l:(real)list))
     (x:real))
    (x:real) [1]
proof
  !(x:real).
      ((\(x:real).
            (\(x:real). (poly:(real)list->real->real) [] (x:real))
            (x:real)) diffl
       (\(x:real). (poly:(real)list->real->real) [] (x:real)) (x:real))
      (x:real) [2]
    by MIZ3_HOL_RAW (fun () -> (fun _ -> (REWRITE_TAC [poly; DIFF_CONST])));
  !(x:real).
      ((\(x:real). (poly:(real)list->real->real) [] (x:real)) diffl
       (poly:(real)list->real->real) [] (x:real))
      (x:real) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SYM (ETA_CONV (parse_term "\\x. poly l x"))]),2;
  !(x:real).
      ((\(x:real). (poly:(real)list->real->real) [] (x:real)) diffl
       (poly:(real)list->real->real)
       ((poly_diff:(real)list->(real)list) [])
       (x:real))
      (x:real) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [POLY_DIFF_CLAUSES]),3;
  !(h:real) (t:(real)list).
      (!(x:real).
           ((\(x:real).
                 (poly:(real)list->real->real) (t:(real)list) (x:real)) diffl
            (poly:(real)list->real->real)
            ((poly_diff:(real)list->(real)list) (t:(real)list))
            (x:real))
           (x:real))
      ==> (!(x:real).
               ((\(x:real).
                     (poly:(real)list->real->real)
                     ((CONS:real->(real)list->(real)list) (h:real)
                     (t:(real)list))
                     (x:real)) diffl
                (poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)))
                (x:real))
               (x:real)) [5]
  proof
    let h be real;
    let t be (real)list;
    assume !(x:real).
               ((\(x:real).
                     (poly:(real)list->real->real) (t:(real)list)
                     (x:real)) diffl
                (poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list) (t:(real)list))
                (x:real))
               (x:real) [6];
    !(x:real).
        ((\(x:real).
              (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real)))) diffl
         (poly:(real)list->real->real)
         ((poly_diff_aux:num->(real)list->(real)list) 1 (t:(real)list))
         (x:real))
        (x:real) [7]
    proof
      let x be real;
      ((\(x:real).
            (real_add:real->real->real) (h:real)
            ((real_mul:real->real->real) (x:real)
            ((poly:(real)list->real->real) (t:(real)list) (x:real)))) diffl
       (real_add:real->real->real) ((real_of_num:num->real)0)
       ((poly:(real)list->real->real)
        ((poly_diff_aux:num->(real)list->(real)list) 1 (t:(real)list))
       (x:real)))
      (x:real)
      ==> ((\(x:real).
                (real_add:real->real->real) (h:real)
                ((real_mul:real->real->real) (x:real)
                ((poly:(real)list->real->real) (t:(real)list) (x:real)))) diffl
           (poly:(real)list->real->real)
           ((poly_diff_aux:num->(real)list->(real)list) 1
           (t:(real)list))
           (x:real))
          (x:real) [8]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [REAL_ADD_LID]),6;
      ((\(x:real).
            (real_add:real->real->real)
            ((\(x:real). (h:real)) (x:real))
            ((\(x:real).
                  (real_mul:real->real->real) (x:real)
                  ((poly:(real)list->real->real) (t:(real)list)
                  (x:real)))
            (x:real))) diffl
       (real_add:real->real->real) ((real_of_num:num->real)0)
       ((poly:(real)list->real->real)
        ((poly_diff_aux:num->(real)list->(real)list) 1 (t:(real)list))
       (x:real)))
      (x:real)
      ==> ((\(x:real).
                (real_add:real->real->real) (h:real)
                ((real_mul:real->real->real) (x:real)
                ((poly:(real)list->real->real) (t:(real)list) (x:real)))) diffl
           (poly:(real)list->real->real)
           ((poly_diff_aux:num->(real)list->(real)list) 1
           (t:(real)list))
           (x:real))
          (x:real) [9]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (BETA_TAC)),6,8;
      ((\(x:real). (h:real)) diffl (real_of_num:num->real)0) (x:real) /\
      ((\(x:real).
            (real_mul:real->real->real) (x:real)
            ((poly:(real)list->real->real) (t:(real)list) (x:real))) diffl
       (poly:(real)list->real->real)
       ((poly_diff_aux:num->(real)list->(real)list) 1 (t:(real)list))
       (x:real))
      (x:real)
      ==> ((\(x:real).
                (real_add:real->real->real) (h:real)
                ((real_mul:real->real->real) (x:real)
                ((poly:(real)list->real->real) (t:(real)list) (x:real)))) diffl
           (poly:(real)list->real->real)
           ((poly_diff_aux:num->(real)list->(real)list) 1
           (t:(real)list))
           (x:real))
          (x:real) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_ADD))),6,9;
      ((\(x:real).
            (real_mul:real->real->real) (x:real)
            ((poly:(real)list->real->real) (t:(real)list) (x:real))) diffl
       (poly:(real)list->real->real)
       ((poly_diff_aux:num->(real)list->(real)list) 1 (t:(real)list))
       (x:real))
      (x:real)
      ==> ((\(x:real).
                (real_add:real->real->real) (h:real)
                ((real_mul:real->real->real) (x:real)
                ((poly:(real)list->real->real) (t:(real)list) (x:real)))) diffl
           (poly:(real)list->real->real)
           ((poly_diff_aux:num->(real)list->(real)list) 1
           (t:(real)list))
           (x:real))
          (x:real) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o) MP_TAC
     (CONJ (SPECL [parse_term "h:real"; parse_term "x:real"] DIFF_CONST)))),6,10;
      ((\(x:real).
            (real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) 1)
            ((poly:(real)list->real->real) (t:(real)list) (x:real))) diffl
       (poly:(real)list->real->real)
       ((poly_diff_aux:num->(real)list->(real)list) 1 (t:(real)list))
       (x:real))
      (x:real)
      ==> ((\(x:real).
                (real_add:real->real->real) (h:real)
                ((real_mul:real->real->real) (x:real)
                ((poly:(real)list->real->real) (t:(real)list) (x:real)))) diffl
           (poly:(real)list->real->real)
           ((poly_diff_aux:num->(real)list->(real)list) 1
           (t:(real)list))
           (x:real))
          (x:real) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [POW_1]),6,11;
      ((\(x:real).
            (real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) 1)
            ((poly:(real)list->real->real) (t:(real)list) (x:real))) diffl
       (real_mul:real->real->real)
       ((real_pow:real->num->real) (x:real) 0)
       ((poly:(real)list->real->real)
        ((poly_diff_aux:num->(real)list->(real)list) 1 (t:(real)list))
       (x:real)))
      (x:real)
      ==> ((\(x:real).
                (real_add:real->real->real) (h:real)
                ((real_mul:real->real->real) (x:real)
                ((poly:(real)list->real->real) (t:(real)list) (x:real)))) diffl
           (poly:(real)list->real->real)
           ((poly_diff_aux:num->(real)list->(real)list) 1
           (t:(real)list))
           (x:real))
          (x:real) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [pow; REAL_MUL_LID]),6,12;
      ((\(x:real).
            (real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) ((SUC:num->num) 0))
            ((poly:(real)list->real->real) (t:(real)list) (x:real))) diffl
       (real_mul:real->real->real)
       ((real_pow:real->num->real) (x:real) 0)
       ((poly:(real)list->real->real)
        ((poly_diff_aux:num->(real)list->(real)list) ((SUC:num->num) 0)
        (t:(real)list))
       (x:real)))
      (x:real)
      ==> ((\(x:real).
                (real_add:real->real->real) (h:real)
                ((real_mul:real->real->real) (x:real)
                ((poly:(real)list->real->real) (t:(real)list) (x:real)))) diffl
           (poly:(real)list->real->real)
           ((poly_diff_aux:num->(real)list->(real)list) 1
           (t:(real)list))
           (x:real))
          (x:real) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SYM (num_CONV (parse_term "1"))]),6,13;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "t:(real)list"; parse_term "0"; parse_term "x:real"]
     POLY_DIFF_LEMMA)),6,14;
    !(x:real).
        ((\(x:real).
              (\(x:real).
                   (poly:(real)list->real->real)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list))
                   (x:real))
              (x:real)) diffl
         (\(x:real).
              (poly:(real)list->real->real)
              ((poly_diff_aux:num->(real)list->(real)list) 1
              (t:(real)list))
              (x:real))
         (x:real))
        (x:real) [15]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly; DIFF_CONST])),6,7;
    !(x:real).
        ((\(x:real).
              (poly:(real)list->real->real)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list))
              (x:real)) diffl
         (poly:(real)list->real->real)
         ((poly_diff_aux:num->(real)list->(real)list) 1 (t:(real)list))
         (x:real))
        (x:real) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [SYM (ETA_CONV (parse_term "\\x. poly l x"))]),6,15;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [POLY_DIFF_CLAUSES]),6,16;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Trivial consequences.                                                     *)
(* ------------------------------------------------------------------------- *)

let POLY_DIFFERENTIABLE = Miz3_inline.prove
 (`!l x. (\x. poly l x) differentiable x`,
  ("@binding:Library/poly.ml:206:4:POLY_DIFFERENTIABLE:0", {miz|!(l:(real)list) (x:real).
    (\(x:real). (poly:(real)list->real->real) (l:(real)list) (x:real)) differentiable
    (x:real) [1]
proof
  let l be (real)list;
  let x be real;
  ((\(x:real). (poly:(real)list->real->real) (l:(real)list) (x:real)) diffl
   (poly:(real)list->real->real)
   ((poly_diff:(real)list->(real)list) (l:(real)list))
   (x:real))
  (x:real) [2] by REWRITE_TAC [POLY_DIFF];
  ?(l':real).
      ((\(x:real).
            (poly:(real)list->real->real) (l:(real)list) (x:real)) diffl
       (l':real))
      (x:real) [3]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term
     "(poly:(real)list->real->real)\n((poly_diff:(real)list->(real)list) (l:(real)list))\n(x:real)")),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [differentiable]),3;
|miz}));;

let POLY_CONT = Miz3_inline.prove
 (`!l x. (\x. poly l x) contl x`,
  ("@binding:Library/poly.ml:212:4:POLY_CONT:0", {miz|!(l:(real)list) (x:real).
    (\(x:real). (poly:(real)list->real->real) (l:(real)list) (x:real)) contl
    (x:real) [1]
proof
  let l be (real)list;
  let x be real;
  ((\(x:real). (poly:(real)list->real->real) (l:(real)list) (x:real)) diffl
   (poly:(real)list->real->real)
   ((poly_diff:(real)list->(real)list) (l:(real)list))
   (x:real))
  (x:real) [2] by MATCH_ACCEPT_TAC POLY_DIFF;
  ?(l':real).
      ((\(x:real).
            (poly:(real)list->real->real) (l:(real)list) (x:real)) diffl
       (l':real))
      (x:real) [3]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term
     "(poly:(real)list->real->real)\n((poly_diff:(real)list->(real)list) (l:(real)list))\n(x:real)")),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DIFF_CONT),3;
|miz}));;

let POLY_IVT_POS = Miz3_inline.prove
 (`!p a b. a < b /\ poly p a < &0 /\ poly p b > &0
           ==> ?x. a < x /\ x < b /\ (poly p x = &0)`,
  ("@binding:Library/poly.ml:218:4:POLY_IVT_POS:0", {miz|!(p:(real)list) (a:real) (b:real).
    (real_lt:real->real->bool) (a:real) (b:real) /\
    (real_lt:real->real->bool)
    ((poly:(real)list->real->real) (p:(real)list) (a:real))
    ((real_of_num:num->real)0) /\
    (real_gt:real->real->bool)
    ((poly:(real)list->real->real) (p:(real)list) (b:real))
    ((real_of_num:num->real)0)
    ==> (?(x:real).
             (real_lt:real->real->bool) (a:real) (x:real) /\
             (real_lt:real->real->bool) (x:real) (b:real) /\
             (poly:(real)list->real->real) (p:(real)list) (x:real) =
             (real_of_num:num->real)0) [1]
proof
  !(a:real) (b:real) (p:(real)list).
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((poly:(real)list->real->real) (p:(real)list) (b:real))
      ==> (real_lt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (a:real))
          ((real_of_num:num->real)0)
      ==> (real_lt:real->real->bool) (a:real) (b:real)
      ==> (?(x:real).
               (real_lt:real->real->bool) (a:real) (x:real) /\
               (real_lt:real->real->bool) (x:real) (b:real) /\
               (poly:(real)list->real->real) (p:(real)list) (x:real) =
               (real_of_num:num->real)0) [2]
  proof
    let a b be real;
    let p be (real)list;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((poly:(real)list->real->real) (p:(real)list) (b:real)) [3];
    assume (real_lt:real->real->bool)
           ((poly:(real)list->real->real) (p:(real)list) (a:real))
           ((real_of_num:num->real)0) [4];
    assume (real_lt:real->real->bool) (a:real) (b:real) [5];
    !(x:real).
        (poly:(real)list->real->real) (p:(real)list) (x:real) =
        (real_of_num:num->real)0
        ==> (real_le:real->real->bool) (x:real) (b:real)
        ==> (real_le:real->real->bool) (a:real) (x:real)
        ==> (?(x:real).
                 (real_lt:real->real->bool) (a:real) (x:real) /\
                 (real_lt:real->real->bool) (x:real) (b:real) /\
                 (poly:(real)list->real->real) (p:(real)list) (x:real) =
                 (real_of_num:num->real)0) [6]
    proof
      let x be real;
      assume (poly:(real)list->real->real) (p:(real)list) (x:real) =
             (real_of_num:num->real)0 [7];
      assume (real_le:real->real->bool) (x:real) (b:real) [8];
      assume (real_le:real->real->bool) (a:real) (x:real) [9];
      (poly:(real)list->real->real) (p:(real)list) (x:real) =
      (real_of_num:num->real)0
      ==> (real_le:real->real->bool) (x:real) (b:real)
      ==> (real_le:real->real->bool) (x:real) (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((poly:(real)list->real->real) (p:(real)list) (b:real))
      ==> (real_lt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (x:real))
          ((real_of_num:num->real)0)
      ==> (real_lt:real->real->bool) (x:real) (b:real)
      ==> (F:bool) [10]
      proof
        assume (poly:(real)list->real->real) (p:(real)list) (x:real) =
               (real_of_num:num->real)0 [11];
        assume (real_le:real->real->bool) (x:real) (b:real) [12];
        assume (real_le:real->real->bool) (x:real) (x:real) [13];
        assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((poly:(real)list->real->real) (p:(real)list) (b:real)) [14];
        assume (real_lt:real->real->bool)
               ((poly:(real)list->real->real) (p:(real)list) (x:real))
               ((real_of_num:num->real)0) [15];
        assume (real_lt:real->real->bool) (x:real) (b:real) [16];
        (real_of_num:num->real)0 = (real_of_num:num->real)0
        ==> (real_le:real->real->bool) (x:real) (b:real)
        ==> (real_le:real->real->bool) (x:real) (x:real)
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((poly:(real)list->real->real) (p:(real)list) (b:real))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_of_num:num->real)0)
        ==> (F:bool) [17]
        proof
          assume (real_of_num:num->real)0 = (real_of_num:num->real)0 [18];
          assume (real_le:real->real->bool) (x:real) (b:real) [19];
          assume (real_le:real->real->bool) (x:real) (x:real) [20];
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (b:real)) [21];
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_of_num:num->real)0) [22];
          (T:bool)
          ==> (real_le:real->real->bool) (x:real) (b:real)
          ==> (real_le:real->real->bool) (x:real) (x:real)
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((poly:(real)list->real->real) (p:(real)list) (b:real))
          ==> (F:bool)
          ==> (F:bool) [23]
          proof
            assume (T:bool) [24];
            assume (real_le:real->real->bool) (x:real) (b:real) [25];
            assume (real_le:real->real->bool) (x:real) (x:real) [26];
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (b:real)) [27];
            assume (F:bool) [28];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (FIRST_ASSUM CONTR_TAC),16,28,27,26,25,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [REAL_LT_REFL])),16,22,21,20,19,18,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM SUBST_ALL_TAC),16,15,14,13,12,11,17;
      ~((a:real) = (x:real)) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),5,4,3,9,8,7,10;
      (poly:(real)list->real->real) (p:(real)list) (b:real) =
      (real_of_num:num->real)0
      ==> (real_le:real->real->bool) (b:real) (b:real)
      ==> (real_le:real->real->bool) (a:real) (b:real)
      ==> (F:bool) [30]
      proof
        assume (poly:(real)list->real->real) (p:(real)list) (b:real) =
               (real_of_num:num->real)0 [31];
        assume (real_le:real->real->bool) (b:real) (b:real) [32];
        assume (real_le:real->real->bool) (a:real) (b:real) [33];
        (real_of_num:num->real)0 = (real_of_num:num->real)0
        ==> (real_le:real->real->bool) (b:real) (b:real)
        ==> (real_le:real->real->bool) (a:real) (b:real)
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_of_num:num->real)0)
        ==> (F:bool) [34]
        proof
          assume (real_of_num:num->real)0 = (real_of_num:num->real)0 [35];
          assume (real_le:real->real->bool) (b:real) (b:real) [36];
          assume (real_le:real->real->bool) (a:real) (b:real) [37];
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_of_num:num->real)0) [38];
          (T:bool)
          ==> (real_le:real->real->bool) (b:real) (b:real)
          ==> (real_le:real->real->bool) (a:real) (b:real)
          ==> (F:bool)
          ==> (F:bool) [39]
          proof
            assume (T:bool) [40];
            assume (real_le:real->real->bool) (b:real) (b:real) [41];
            assume (real_le:real->real->bool) (a:real) (b:real) [42];
            assume (F:bool) [43];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (FIRST_ASSUM CONTR_TAC),5,4,43,42,41,40;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [REAL_LT_REFL])),5,4,38,37,36,35,39;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM SUBST_ALL_TAC),5,4,3,33,32,31,34;
      ~((x:real) = (b:real)) [44]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),5,4,3,9,8,7,30;
      ~((a:real) = (x:real)) /\ ~((x:real) = (b:real)) [45]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,8,7,29,44;
      (real_lt:real->real->bool) (a:real) (x:real) /\
      (real_lt:real->real->bool) (x:real) (b:real) /\
      (poly:(real)list->real->real) (p:(real)list) (x:real) =
      (real_of_num:num->real)0 [46]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_LT_LE]),5,4,3,9,8,7,45;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x:real")),5,4,3,9,8,7,46;
    (?(x:real).
         (real_le:real->real->bool) (a:real) (x:real) /\
         (real_le:real->real->bool) (x:real) (b:real) /\
         (poly:(real)list->real->real) (p:(real)list) (x:real) =
         (real_of_num:num->real)0)
    ==> (?(x:real).
             (real_lt:real->real->bool) (a:real) (x:real) /\
             (real_lt:real->real->bool) (x:real) (b:real) /\
             (poly:(real)list->real->real) (p:(real)list) (x:real) =
             (real_of_num:num->real)0) [47]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:real") STRIP_ASSUME_TAC)),5,4,3,6;
    ((real_le:real->real->bool) (a:real) (b:real) /\
     (real_le:real->real->bool)
     ((poly:(real)list->real->real) (p:(real)list) (a:real))
     ((real_of_num:num->real)0) /\
     (real_le:real->real->bool) ((real_of_num:num->real)0)
     ((poly:(real)list->real->real) (p:(real)list) (b:real))
     ==> (?(x:real).
              (real_le:real->real->bool) (a:real) (x:real) /\
              (real_le:real->real->bool) (x:real) (b:real) /\
              (poly:(real)list->real->real) (p:(real)list) (x:real) =
              (real_of_num:num->real)0))
    ==> (?(x:real).
             (real_lt:real->real->bool) (a:real) (x:real) /\
             (real_lt:real->real->bool) (x:real) (b:real) /\
             (poly:(real)list->real->real) (p:(real)list) (x:real) =
             (real_of_num:num->real)0) [48]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EVERY_ASSUM (fun th -> REWRITE_TAC [MATCH_MP REAL_LT_IMP_LE th])),5,4,3,47;
    ((real_le:real->real->bool) (a:real) (b:real) /\
     ((real_le:real->real->bool)
      ((\(x:real).
            (poly:(real)list->real->real) (p:(real)list) (x:real))
      (a:real))
      ((real_of_num:num->real)0) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((\(x:real).
            (poly:(real)list->real->real) (p:(real)list) (x:real))
      (b:real))) /\
     (!(x:real).
          (real_le:real->real->bool) (a:real) (x:real) /\
          (real_le:real->real->bool) (x:real) (b:real)
          ==> (\(x:real).
                   (poly:(real)list->real->real) (p:(real)list)
                   (x:real)) contl
              (x:real))
     ==> (?(x:real).
              (real_le:real->real->bool) (a:real) (x:real) /\
              (real_le:real->real->bool) (x:real) (b:real) /\
              (\(x:real).
                   (poly:(real)list->real->real) (p:(real)list)
                   (x:real))
              (x:real) =
              (real_of_num:num->real)0))
    ==> (?(x:real).
             (real_lt:real->real->bool) (a:real) (x:real) /\
             (real_lt:real->real->bool) (x:real) (b:real) /\
             (poly:(real)list->real->real) (p:(real)list) (x:real) =
             (real_of_num:num->real)0) [49]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [POLY_CONT])),5,4,3,48;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "\\x. poly p x";
     parse_term "a:real";
     parse_term "b:real";
     parse_term "&0"] IVT)),5,4,3,49;
  !(p:(real)list) (a:real) (b:real).
      (real_lt:real->real->bool) (a:real) (b:real) /\
      (real_lt:real->real->bool)
      ((poly:(real)list->real->real) (p:(real)list) (a:real))
      ((real_of_num:num->real)0) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((poly:(real)list->real->real) (p:(real)list) (b:real))
      ==> (?(x:real).
               (real_lt:real->real->bool) (a:real) (x:real) /\
               (real_lt:real->real->bool) (x:real) (b:real) /\
               (poly:(real)list->real->real) (p:(real)list) (x:real) =
               (real_of_num:num->real)0) [50]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_gt]),50;
|miz}));;

let POLY_IVT_NEG = Miz3_inline.prove
 (`!p a b. a < b /\ poly p a > &0 /\ poly p b < &0
           ==> ?x. a < x /\ x < b /\ (poly p x = &0)`,
  ("@binding:Library/poly.ml:232:4:POLY_IVT_NEG:0", {miz|!(p:(real)list) (a:real) (b:real).
    (real_lt:real->real->bool) (a:real) (b:real) /\
    (real_gt:real->real->bool)
    ((poly:(real)list->real->real) (p:(real)list) (a:real))
    ((real_of_num:num->real)0) /\
    (real_lt:real->real->bool)
    ((poly:(real)list->real->real) (p:(real)list) (b:real))
    ((real_of_num:num->real)0)
    ==> (?(x:real).
             (real_lt:real->real->bool) (a:real) (x:real) /\
             (real_lt:real->real->bool) (x:real) (b:real) /\
             (poly:(real)list->real->real) (p:(real)list) (x:real) =
             (real_of_num:num->real)0) [1]
proof
  !(a:real) (b:real) (p:(real)list).
      (real_lt:real->real->bool)
      ((poly:(real)list->real->real) (p:(real)list) (b:real))
      ((real_of_num:num->real)0)
      ==> (real_gt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (a:real))
          ((real_of_num:num->real)0)
      ==> (real_lt:real->real->bool) (a:real) (b:real)
      ==> (?(x:real).
               (real_lt:real->real->bool) (a:real) (x:real) /\
               (real_lt:real->real->bool) (x:real) (b:real) /\
               (poly:(real)list->real->real) (p:(real)list) (x:real) =
               (real_of_num:num->real)0) [2]
  proof
    let a b be real;
    let p be (real)list;
    assume (real_lt:real->real->bool)
           ((poly:(real)list->real->real) (p:(real)list) (b:real))
           ((real_of_num:num->real)0) [3];
    assume (real_gt:real->real->bool)
           ((poly:(real)list->real->real) (p:(real)list) (a:real))
           ((real_of_num:num->real)0) [4];
    assume (real_lt:real->real->bool) (a:real) (b:real) [5];
    ((real_lt:real->real->bool) (a:real) (b:real) /\
     (real_gt:real->real->bool)
     ((poly:(real)list->real->real) (p:(real)list) (a:real))
     ((real_of_num:num->real)0) /\
     (real_lt:real->real->bool)
     ((poly:(real)list->real->real) (p:(real)list) (b:real))
     ((real_of_num:num->real)0)
     ==> (?(x:real).
              (real_lt:real->real->bool) (a:real) (x:real) /\
              (real_lt:real->real->bool) (x:real) (b:real) /\
              (real_neg:real->real)
              ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
              (real_of_num:num->real)0))
    ==> (?(x:real).
             (real_lt:real->real->bool) (a:real) (x:real) /\
             (real_lt:real->real->bool) (x:real) (b:real) /\
             (poly:(real)list->real->real) (p:(real)list) (x:real) =
             (real_of_num:num->real)0) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [REAL_ARITH (parse_term "(--x = &0) <=> (x = &0)")]),5,4,3;
    (!(a:real) (b:real).
         (real_lt:real->real->bool) (a:real) (b:real) /\
         (real_gt:real->real->bool)
         ((poly:(real)list->real->real) (p:(real)list) (a:real))
         ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool)
         ((poly:(real)list->real->real) (p:(real)list) (b:real))
         ((real_of_num:num->real)0)
         ==> (?(x:real).
                  (real_lt:real->real->bool) (a:real) (x:real) /\
                  (real_lt:real->real->bool) (x:real) (b:real) /\
                  (real_neg:real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (x:real)) =
                  (real_of_num:num->real)0))
    ==> (?(x:real).
             (real_lt:real->real->bool) (a:real) (x:real) /\
             (real_lt:real->real->bool) (x:real) (b:real) /\
             (poly:(real)list->real->real) (p:(real)list) (x:real) =
             (real_of_num:num->real)0) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "a:real"; parse_term "b:real"]))),5,4,3,6;
    (!(a:real) (b:real).
         (real_lt:real->real->bool) (a:real) (b:real) /\
         (real_lt:real->real->bool)
         ((poly:(real)list->real->real)
          ((poly_neg:(real)list->(real)list) (p:(real)list))
         (a:real))
         ((real_of_num:num->real)0) /\
         (real_gt:real->real->bool)
         ((poly:(real)list->real->real)
          ((poly_neg:(real)list->(real)list) (p:(real)list))
         (b:real))
         ((real_of_num:num->real)0)
         ==> (?(x:real).
                  (real_lt:real->real->bool) (a:real) (x:real) /\
                  (real_lt:real->real->bool) (x:real) (b:real) /\
                  (poly:(real)list->real->real)
                  ((poly_neg:(real)list->(real)list) (p:(real)list))
                  (x:real) =
                  (real_of_num:num->real)0))
    ==> (?(x:real).
             (real_lt:real->real->bool) (a:real) (x:real) /\
             (real_lt:real->real->bool) (x:real) (b:real) /\
             (poly:(real)list->real->real) (p:(real)list) (x:real) =
             (real_of_num:num->real)0) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [POLY_NEG;
  REAL_ARITH (parse_term "(--x < &0 <=> x > &0) /\\ (--x > &0 <=> x < &0)")]),5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "poly_neg p") POLY_IVT_POS)),5,4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let POLY_MVT = Miz3_inline.prove
 (`!p a b. a < b ==>
           ?x. a < x /\ x < b /\
              (poly p b - poly p a = (b - a) * poly (diff p) x)`,
  ("@binding:Library/poly.ml:241:4:POLY_MVT:0", {miz|!(p:(real)list) (a:real) (b:real).
    (real_lt:real->real->bool) (a:real) (b:real)
    ==> (?(x:real).
             (real_lt:real->real->bool) (a:real) (x:real) /\
             (real_lt:real->real->bool) (x:real) (b:real) /\
             (real_sub:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (b:real))
             ((poly:(real)list->real->real) (p:(real)list) (a:real)) =
             (real_mul:real->real->real)
             ((real_sub:real->real->real) (b:real) (a:real))
             ((poly:(real)list->real->real)
              ((poly_diff:(real)list->(real)list) (p:(real)list))
             (x:real))) [1]
proof
  !(b:real) (a:real) (p:(real)list).
      (real_lt:real->real->bool) (a:real) (b:real)
      ==> (?(x:real).
               (real_lt:real->real->bool) (a:real) (x:real) /\
               (real_lt:real->real->bool) (x:real) (b:real) /\
               (real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (b:real))
               ((poly:(real)list->real->real) (p:(real)list) (a:real)) =
               (real_mul:real->real->real)
               ((real_sub:real->real->real) (b:real) (a:real))
               ((poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))
               (x:real))) [2]
  proof
    let b a be real;
    let p be (real)list;
    assume (real_lt:real->real->bool) (a:real) (b:real) [3];
    !(l:real).
        (?(z:real).
             (real_lt:real->real->bool) (a:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (b:real) /\
             ((poly:(real)list->real->real) (p:(real)list) diffl
              (l:real))
             (z:real) /\
             (real_sub:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (b:real))
             ((poly:(real)list->real->real) (p:(real)list) (a:real)) =
             (real_mul:real->real->real)
             ((real_sub:real->real->real) (b:real) (a:real))
             (l:real))
        ==> (?(x:real).
                 (real_lt:real->real->bool) (a:real) (x:real) /\
                 (real_lt:real->real->bool) (x:real) (b:real) /\
                 (real_sub:real->real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (b:real))
                 ((poly:(real)list->real->real) (p:(real)list)
                 (a:real)) =
                 (real_mul:real->real->real)
                 ((real_sub:real->real->real) (b:real) (a:real))
                 ((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))
                 (x:real))) [4]
    proof
      let l be real;
      !(x:real).
          (real_sub:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (b:real))
          ((poly:(real)list->real->real) (p:(real)list) (a:real)) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) (b:real) (a:real))
          (l:real)
          ==> ((poly:(real)list->real->real) (p:(real)list) diffl
               (l:real))
              (x:real)
          ==> (real_lt:real->real->bool) (x:real) (b:real)
          ==> (real_lt:real->real->bool) (a:real) (x:real)
          ==> (?(x:real).
                   (real_lt:real->real->bool) (a:real) (x:real) /\
                   (real_lt:real->real->bool) (x:real) (b:real) /\
                   (real_sub:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (b:real))
                   ((poly:(real)list->real->real) (p:(real)list)
                   (a:real)) =
                   (real_mul:real->real->real)
                   ((real_sub:real->real->real) (b:real) (a:real))
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x:real))) [5]
      proof
        let x be real;
        assume (real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (b:real))
               ((poly:(real)list->real->real) (p:(real)list) (a:real)) =
               (real_mul:real->real->real)
               ((real_sub:real->real->real) (b:real) (a:real))
               (l:real) [6];
        assume ((poly:(real)list->real->real) (p:(real)list) diffl
                (l:real))
               (x:real) [7];
        assume (real_lt:real->real->bool) (x:real) (b:real) [8];
        assume (real_lt:real->real->bool) (a:real) (x:real) [9];
        ((poly:(real)list->real->real) (p:(real)list) diffl (l:real))
        (x:real) /\
        ((poly:(real)list->real->real) (p:(real)list) diffl
         (poly:(real)list->real->real)
         ((poly_diff:(real)list->(real)list) (p:(real)list))
         (x:real))
        (x:real) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [CONV_RULE (DEPTH_CONV ETA_CONV) (SPEC_ALL POLY_DIFF)]),3,9,8,7,6;
        ?(x':real).
            ((poly:(real)list->real->real) (p:(real)list) diffl
             (l:real))
            (x':real) /\
            ((poly:(real)list->real->real) (p:(real)list) diffl
             (poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
             (x:real))
            (x':real) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x:real")),3,9,8,7,6,10;
        ?(f:real->real) (x':real).
            ((f:real->real) diffl (l:real)) (x':real) /\
            ((f:real->real) diffl
             (poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
             (x:real))
            (x':real) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "poly p")),3,9,8,7,6,11;
        (l:real) =
        (poly:(real)list->real->real)
        ((poly_diff:(real)list->(real)list) (p:(real)list))
        (x:real) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIFF_UNIQ),3,9,8,7,6,12;
        (real_mul:real->real->real)
        ((real_sub:real->real->real) (b:real) (a:real))
        (l:real) =
        (real_mul:real->real->real)
        ((real_sub:real->real->real) (b:real) (a:real))
        ((poly:(real)list->real->real)
         ((poly_diff:(real)list->(real)list) (p:(real)list))
        (x:real)) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,9,8,7,6,13;
        (real_lt:real->real->bool) (a:real) (x:real) /\
        (real_lt:real->real->bool) (x:real) (b:real) /\
        (real_sub:real->real->real)
        ((poly:(real)list->real->real) (p:(real)list) (b:real))
        ((poly:(real)list->real->real) (p:(real)list) (a:real)) =
        (real_mul:real->real->real)
        ((real_sub:real->real->real) (b:real) (a:real))
        ((poly:(real)list->real->real)
         ((poly_diff:(real)list->(real)list) (p:(real)list))
        (x:real)) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,9,8,7,6,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x:real")),3,9,8,7,6,15;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:real") STRIP_ASSUME_TAC)),3,5;
    (?(l:real) (z:real).
         (real_lt:real->real->bool) (a:real) (z:real) /\
         (real_lt:real->real->bool) (z:real) (b:real) /\
         ((poly:(real)list->real->real) (p:(real)list) diffl (l:real))
         (z:real) /\
         (real_sub:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (b:real))
         ((poly:(real)list->real->real) (p:(real)list) (a:real)) =
         (real_mul:real->real->real)
         ((real_sub:real->real->real) (b:real) (a:real))
         (l:real))
    ==> (?(x:real).
             (real_lt:real->real->bool) (a:real) (x:real) /\
             (real_lt:real->real->bool) (x:real) (b:real) /\
             (real_sub:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (b:real))
             ((poly:(real)list->real->real) (p:(real)list) (a:real)) =
             (real_mul:real->real->real)
             ((real_sub:real->real->real) (b:real) (a:real))
             ((poly:(real)list->real->real)
              ((poly_diff:(real)list->(real)list) (p:(real)list))
             (x:real))) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "l:real") MP_TAC)),3,4;
    ((real_lt:real->real->bool) (a:real) (b:real) /\
     (!(x:real).
          (real_le:real->real->bool) (a:real) (x:real) /\
          (real_le:real->real->bool) (x:real) (b:real)
          ==> (poly:(real)list->real->real) (p:(real)list) contl
              (x:real)) /\
     (!(x:real).
          (real_lt:real->real->bool) (a:real) (x:real) /\
          (real_lt:real->real->bool) (x:real) (b:real)
          ==> (poly:(real)list->real->real) (p:(real)list) differentiable
              (x:real))
     ==> (?(l:real) (z:real).
              (real_lt:real->real->bool) (a:real) (z:real) /\
              (real_lt:real->real->bool) (z:real) (b:real) /\
              ((poly:(real)list->real->real) (p:(real)list) diffl
               (l:real))
              (z:real) /\
              (real_sub:real->real->real)
              ((poly:(real)list->real->real) (p:(real)list) (b:real))
              ((poly:(real)list->real->real) (p:(real)list) (a:real)) =
              (real_mul:real->real->real)
              ((real_sub:real->real->real) (b:real) (a:real))
              (l:real)))
    ==> (?(x:real).
             (real_lt:real->real->bool) (a:real) (x:real) /\
             (real_lt:real->real->bool) (x:real) (b:real) /\
             (real_sub:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (b:real))
             ((poly:(real)list->real->real) (p:(real)list) (a:real)) =
             (real_mul:real->real->real)
             ((real_sub:real->real->real) (b:real) (a:real))
             ((poly:(real)list->real->real)
              ((poly_diff:(real)list->(real)list) (p:(real)list))
             (x:real))) [17] by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [CONV_RULE (DEPTH_CONV ETA_CONV) (SPEC_ALL POLY_CONT);
  CONV_RULE (DEPTH_CONV ETA_CONV) (SPEC_ALL POLY_DIFFERENTIABLE)]),3,16;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "poly p"; parse_term "a:real"; parse_term "b:real"] MVT)),3,17;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let POLY_MVT_ADD = Miz3_inline.prove
 (`!p a x. ?y. abs(y) <= abs(x) /\
               (poly p (a + x) = poly p a + x * poly (diff p) (a + y))`,
  ("@binding:Library/poly.ml:256:4:POLY_MVT_ADD:0", {miz|!(p:(real)list) (a:real) (x:real).
    ?(y:real).
        (real_le:real->real->bool) ((real_abs:real->real) (y:real))
        ((real_abs:real->real) (x:real)) /\
        (poly:(real)list->real->real) (p:(real)list)
        ((real_add:real->real->real) (a:real) (x:real)) =
        (real_add:real->real->real)
        ((poly:(real)list->real->real) (p:(real)list) (a:real))
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real)
         ((poly_diff:(real)list->(real)list) (p:(real)list))
        ((real_add:real->real->real) (a:real) (y:real)))) [1]
proof
  !(x:real) (a:real) (p:(real)list).
      ?(y:real).
          (real_le:real->real->bool) ((real_abs:real->real) (y:real))
          ((real_abs:real->real) (x:real)) /\
          (poly:(real)list->real->real) (p:(real)list)
          ((real_add:real->real->real) (a:real) (x:real)) =
          (real_add:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (a:real))
          ((real_mul:real->real->real) (x:real)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          ((real_add:real->real->real) (a:real) (y:real)))) [2]
  proof
    let x a be real;
    let p be (real)list;
    (x:real) = (real_of_num:num->real)0
    ==> (?(y:real).
             (real_le:real->real->bool)
             ((real_abs:real->real) (y:real))
             ((real_abs:real->real) (x:real)) /\
             (poly:(real)list->real->real) (p:(real)list)
             ((real_add:real->real->real) (a:real) (x:real)) =
             (real_add:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (a:real))
             ((real_mul:real->real->real) (x:real)
             ((poly:(real)list->real->real)
              ((poly_diff:(real)list->(real)list) (p:(real)list))
             ((real_add:real->real->real) (a:real) (y:real))))) [3]
    proof
      assume (x:real) = (real_of_num:num->real)0 [4];
      (real_le:real->real->bool)
      ((real_abs:real->real) ((real_of_num:num->real)0))
      ((real_abs:real->real) (x:real)) /\
      (poly:(real)list->real->real) (p:(real)list)
      ((real_add:real->real->real) (a:real) (x:real)) =
      (real_add:real->real->real)
      ((poly:(real)list->real->real) (p:(real)list) (a:real))
      ((real_mul:real->real->real) (x:real)
      ((poly:(real)list->real->real)
       ((poly_diff:(real)list->(real)list) (p:(real)list))
      ((real_add:real->real->real) (a:real) ((real_of_num:num->real)0)))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_LE_REFL; REAL_ADD_RID; REAL_MUL_LZERO]),4;
    qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "&0")),4,5;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (?(y:real).
             (real_le:real->real->bool)
             ((real_abs:real->real) (y:real))
             ((real_abs:real->real) (x:real)) /\
             (poly:(real)list->real->real) (p:(real)list)
             ((real_add:real->real->real) (a:real) (x:real)) =
             (real_add:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (a:real))
             ((real_mul:real->real->real) (x:real)
             ((poly:(real)list->real->real)
              ((poly_diff:(real)list->(real)list) (p:(real)list))
             ((real_add:real->real->real) (a:real) (y:real))))) [6]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (x:real) [7];
      !(z:real).
          (real_lt:real->real->bool) (a:real) (z:real) /\
          (real_lt:real->real->bool) (z:real)
          ((real_add:real->real->real) (a:real) (x:real)) /\
          (real_sub:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list)
          ((real_add:real->real->real) (a:real) (x:real)))
          ((poly:(real)list->real->real) (p:(real)list) (a:real)) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real)
           ((real_add:real->real->real) (a:real) (x:real))
          (a:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (z:real))
          ==> (?(y:real).
                   (real_le:real->real->bool)
                   ((real_abs:real->real) (y:real))
                   ((real_abs:real->real) (x:real)) /\
                   (poly:(real)list->real->real) (p:(real)list)
                   ((real_add:real->real->real) (a:real) (x:real)) =
                   (real_add:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (a:real))
                   ((real_mul:real->real->real) (x:real)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   ((real_add:real->real->real) (a:real) (y:real))))) [8]
      proof
        let z be real;
        (poly:(real)list->real->real) (p:(real)list)
        ((real_add:real->real->real) (a:real) (x:real)) =
        (real_add:real->real->real)
        ((poly:(real)list->real->real) (p:(real)list) (a:real))
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real)
         ((poly_diff:(real)list->(real)list) (p:(real)list))
        (z:real)))
        ==> (real_lt:real->real->bool) (z:real)
            ((real_add:real->real->real) (a:real) (x:real))
        ==> (real_lt:real->real->bool) (a:real) (z:real)
        ==> (?(y:real).
                 (real_le:real->real->bool)
                 ((real_abs:real->real) (y:real))
                 ((real_abs:real->real) (x:real)) /\
                 (poly:(real)list->real->real) (p:(real)list)
                 ((real_add:real->real->real) (a:real) (x:real)) =
                 (real_add:real->real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (a:real))
                 ((real_mul:real->real->real) (x:real)
                 ((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))
                 ((real_add:real->real->real) (a:real) (y:real))))) [9]
        proof
          assume (poly:(real)list->real->real) (p:(real)list)
                 ((real_add:real->real->real) (a:real) (x:real)) =
                 (real_add:real->real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (a:real))
                 ((real_mul:real->real->real) (x:real)
                 ((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))
                 (z:real))) [10];
          assume (real_lt:real->real->bool) (z:real)
                 ((real_add:real->real->real) (a:real) (x:real)) [11];
          assume (real_lt:real->real->bool) (a:real) (z:real) [12];
          (real_lt:real->real->bool) (z:real)
          ((real_add:real->real->real) (a:real) (x:real))
          ==> (real_lt:real->real->bool) (a:real) (z:real)
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (x:real)
          ==> (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (z:real) (a:real)))
              ((real_abs:real->real) (x:real)) [13]
            by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),10;
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (z:real) (a:real)))
          ((real_abs:real->real) (x:real)) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "&0 < x"; parse_term "a < z"; parse_term "z < a + x"]),7,12,11,10,13;
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (z:real) (a:real)))
          ((real_abs:real->real) (x:real)) /\
          (real_mul:real->real->real) (x:real)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (z:real)) =
          (real_mul:real->real->real) (x:real)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          ((real_add:real->real->real) (a:real)
          ((real_sub:real->real->real) (z:real) (a:real)))) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "x + (y - x) = y")]),7,12,11,10,14;
          ?(y:real).
              (real_le:real->real->bool)
              ((real_abs:real->real) (y:real))
              ((real_abs:real->real) (x:real)) /\
              (real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (z:real)) =
              (real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              ((real_add:real->real->real) (a:real) (y:real))) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z - a")),7,12,11,10,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_EQ_ADD_LCANCEL]),7,12,11,10,16;
        (real_lt:real->real->bool) (a:real) (z:real) /\
        (real_lt:real->real->bool) (z:real)
        ((real_add:real->real->real) (a:real) (x:real)) /\
        (poly:(real)list->real->real) (p:(real)list)
        ((real_add:real->real->real) (a:real) (x:real)) =
        (real_add:real->real->real)
        ((poly:(real)list->real->real) (p:(real)list) (a:real))
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real)
         ((poly_diff:(real)list->(real)list) (p:(real)list))
        (z:real)))
        ==> (?(y:real).
                 (real_le:real->real->bool)
                 ((real_abs:real->real) (y:real))
                 ((real_abs:real->real) (x:real)) /\
                 (poly:(real)list->real->real) (p:(real)list)
                 ((real_add:real->real->real) (a:real) (x:real)) =
                 (real_add:real->real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (a:real))
                 ((real_mul:real->real->real) (x:real)
                 ((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))
                 ((real_add:real->real->real) (a:real) (y:real))))) [17]
          by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),7,9;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(x - y = ((a + b) - a) * z) <=>\n                            (x = y + b * z)")]),7,17;
      (?(x':real).
           (real_lt:real->real->bool) (a:real) (x':real) /\
           (real_lt:real->real->bool) (x':real)
           ((real_add:real->real->real) (a:real) (x:real)) /\
           (real_sub:real->real->real)
           ((poly:(real)list->real->real) (p:(real)list)
           ((real_add:real->real->real) (a:real) (x:real)))
           ((poly:(real)list->real->real) (p:(real)list) (a:real)) =
           (real_mul:real->real->real)
           ((real_sub:real->real->real)
            ((real_add:real->real->real) (a:real) (x:real))
           (a:real))
           ((poly:(real)list->real->real)
            ((poly_diff:(real)list->(real)list) (p:(real)list))
           (x':real)))
      ==> (?(y:real).
               (real_le:real->real->bool)
               ((real_abs:real->real) (y:real))
               ((real_abs:real->real) (x:real)) /\
               (poly:(real)list->real->real) (p:(real)list)
               ((real_add:real->real->real) (a:real) (x:real)) =
               (real_add:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (a:real))
               ((real_mul:real->real->real) (x:real)
               ((poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))
               ((real_add:real->real->real) (a:real) (y:real))))) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:real") MP_TAC)),7,8;
      ((real_lt:real->real->bool) (a:real)
       ((real_add:real->real->real) (a:real) (x:real))
       ==> (?(x':real).
                (real_lt:real->real->bool) (a:real) (x':real) /\
                (real_lt:real->real->bool) (x':real)
                ((real_add:real->real->real) (a:real) (x:real)) /\
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list)
                ((real_add:real->real->real) (a:real) (x:real)))
                ((poly:(real)list->real->real) (p:(real)list) (a:real)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real)
                 ((real_add:real->real->real) (a:real) (x:real))
                (a:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (x':real))))
      ==> (?(y:real).
               (real_le:real->real->bool)
               ((real_abs:real->real) (y:real))
               ((real_abs:real->real) (x:real)) /\
               (poly:(real)list->real->real) (p:(real)list)
               ((real_add:real->real->real) (a:real) (x:real)) =
               (real_add:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (a:real))
               ((real_mul:real->real->real) (x:real)
               ((poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))
               ((real_add:real->real->real) (a:real) (y:real))))) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_LT_ADDR]),7,18;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "p:real list"; parse_term "a:real"; parse_term "a + x"]
     POLY_MVT)),7,19;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (x:real))
    ==> (?(y:real).
             (real_le:real->real->bool)
             ((real_abs:real->real) (y:real))
             ((real_abs:real->real) (x:real)) /\
             (poly:(real)list->real->real) (p:(real)list)
             ((real_add:real->real->real) (a:real) (x:real)) =
             (real_add:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (a:real))
             ((real_mul:real->real->real) (x:real)
             ((poly:(real)list->real->real)
              ((poly_diff:(real)list->(real)list) (p:(real)list))
             ((real_add:real->real->real) (a:real) (y:real))))) [20]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_neg:real->real) (x:real)) [21];
      !(z:real).
          (real_lt:real->real->bool)
          ((real_add:real->real->real) (a:real) (x:real))
          (z:real) /\
          (real_lt:real->real->bool) (z:real) (a:real) /\
          (real_sub:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (a:real))
          ((poly:(real)list->real->real) (p:(real)list)
          ((real_add:real->real->real) (a:real) (x:real))) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) (a:real)
          ((real_add:real->real->real) (a:real) (x:real)))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (z:real))
          ==> (?(y:real).
                   (real_le:real->real->bool)
                   ((real_abs:real->real) (y:real))
                   ((real_abs:real->real) (x:real)) /\
                   (poly:(real)list->real->real) (p:(real)list)
                   ((real_add:real->real->real) (a:real) (x:real)) =
                   (real_add:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (a:real))
                   ((real_mul:real->real->real) (x:real)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   ((real_add:real->real->real) (a:real) (y:real))))) [22]
      proof
        let z be real;
        (poly:(real)list->real->real) (p:(real)list) (a:real) =
        (real_add:real->real->real)
        ((poly:(real)list->real->real) (p:(real)list)
        ((real_add:real->real->real) (a:real) (x:real)))
        ((real_mul:real->real->real) (x:real)
        ((real_neg:real->real)
        ((poly:(real)list->real->real)
         ((poly_diff:(real)list->(real)list) (p:(real)list))
        (z:real))))
        ==> (real_lt:real->real->bool) (z:real) (a:real)
        ==> (real_lt:real->real->bool)
            ((real_add:real->real->real) (a:real) (x:real))
            (z:real)
        ==> (?(y:real).
                 (real_le:real->real->bool)
                 ((real_abs:real->real) (y:real))
                 ((real_abs:real->real) (x:real)) /\
                 (poly:(real)list->real->real) (p:(real)list)
                 ((real_add:real->real->real) (a:real) (x:real)) =
                 (real_add:real->real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (a:real))
                 ((real_mul:real->real->real) (x:real)
                 ((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))
                 ((real_add:real->real->real) (a:real) (y:real))))) [23]
        proof
          assume (poly:(real)list->real->real) (p:(real)list) (a:real) =
                 (real_add:real->real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 ((real_add:real->real->real) (a:real) (x:real)))
                 ((real_mul:real->real->real) (x:real)
                 ((real_neg:real->real)
                 ((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))
                 (z:real)))) [24];
          assume (real_lt:real->real->bool) (z:real) (a:real) [25];
          assume (real_lt:real->real->bool)
                 ((real_add:real->real->real) (a:real) (x:real))
                 (z:real) [26];
          (real_lt:real->real->bool) (z:real) (a:real)
          ==> (real_lt:real->real->bool)
              ((real_add:real->real->real) (a:real) (x:real))
              (z:real)
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_neg:real->real) (x:real))
          ==> (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (z:real) (a:real)))
              ((real_abs:real->real) (x:real)) /\
              (poly:(real)list->real->real) (p:(real)list)
              ((real_add:real->real->real) (a:real) (x:real)) =
              (real_add:real->real->real)
              ((real_add:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list)
               ((real_add:real->real->real) (a:real) (x:real)))
              ((real_mul:real->real->real) (x:real)
              ((real_neg:real->real)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (z:real)))))
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (z:real))) [27]
            by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),24;
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (z:real) (a:real)))
          ((real_abs:real->real) (x:real)) /\
          (poly:(real)list->real->real) (p:(real)list)
          ((real_add:real->real->real) (a:real) (x:real)) =
          (real_add:real->real->real)
          ((real_add:real->real->real)
           ((poly:(real)list->real->real) (p:(real)list)
           ((real_add:real->real->real) (a:real) (x:real)))
          ((real_mul:real->real->real) (x:real)
          ((real_neg:real->real)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (z:real)))))
          ((real_mul:real->real->real) (x:real)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (z:real))) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "&0 < --x"; parse_term "a + x < z"; parse_term "z < a"]),21,26,25,24,27;
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (z:real) (a:real)))
          ((real_abs:real->real) (x:real)) /\
          (poly:(real)list->real->real) (p:(real)list)
          ((real_add:real->real->real) (a:real) (x:real)) =
          (real_add:real->real->real)
          ((real_add:real->real->real)
           ((poly:(real)list->real->real) (p:(real)list)
           ((real_add:real->real->real) (a:real) (x:real)))
          ((real_mul:real->real->real) (x:real)
          ((real_neg:real->real)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (z:real)))))
          ((real_mul:real->real->real) (x:real)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          ((real_add:real->real->real) (a:real)
          ((real_sub:real->real->real) (z:real) (a:real))))) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "x + (y - x) = y")]),21,26,25,24,28;
          ?(y:real).
              (real_le:real->real->bool)
              ((real_abs:real->real) (y:real))
              ((real_abs:real->real) (x:real)) /\
              (poly:(real)list->real->real) (p:(real)list)
              ((real_add:real->real->real) (a:real) (x:real)) =
              (real_add:real->real->real)
              ((real_add:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list)
               ((real_add:real->real->real) (a:real) (x:real)))
              ((real_mul:real->real->real) (x:real)
              ((real_neg:real->real)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (z:real)))))
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              ((real_add:real->real->real) (a:real) (y:real)))) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z - a")),21,26,25,24,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_EQ_ADD_LCANCEL]),21,26,25,24,30;
        (real_lt:real->real->bool)
        ((real_add:real->real->real) (a:real) (x:real))
        (z:real) /\
        (real_lt:real->real->bool) (z:real) (a:real) /\
        (poly:(real)list->real->real) (p:(real)list) (a:real) =
        (real_add:real->real->real)
        ((poly:(real)list->real->real) (p:(real)list)
        ((real_add:real->real->real) (a:real) (x:real)))
        ((real_mul:real->real->real) (x:real)
        ((real_neg:real->real)
        ((poly:(real)list->real->real)
         ((poly_diff:(real)list->(real)list) (p:(real)list))
        (z:real))))
        ==> (?(y:real).
                 (real_le:real->real->bool)
                 ((real_abs:real->real) (y:real))
                 ((real_abs:real->real) (x:real)) /\
                 (poly:(real)list->real->real) (p:(real)list)
                 ((real_add:real->real->real) (a:real) (x:real)) =
                 (real_add:real->real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (a:real))
                 ((real_mul:real->real->real) (x:real)
                 ((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))
                 ((real_add:real->real->real) (a:real) (y:real))))) [31]
          by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),21,23;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(x - y = (a - (a + b)) * z) <=>\n                            (x = y + b * --z)")]),21,31;
      (?(x':real).
           (real_lt:real->real->bool)
           ((real_add:real->real->real) (a:real) (x:real))
           (x':real) /\
           (real_lt:real->real->bool) (x':real) (a:real) /\
           (real_sub:real->real->real)
           ((poly:(real)list->real->real) (p:(real)list) (a:real))
           ((poly:(real)list->real->real) (p:(real)list)
           ((real_add:real->real->real) (a:real) (x:real))) =
           (real_mul:real->real->real)
           ((real_sub:real->real->real) (a:real)
           ((real_add:real->real->real) (a:real) (x:real)))
           ((poly:(real)list->real->real)
            ((poly_diff:(real)list->(real)list) (p:(real)list))
           (x':real)))
      ==> (?(y:real).
               (real_le:real->real->bool)
               ((real_abs:real->real) (y:real))
               ((real_abs:real->real) (x:real)) /\
               (poly:(real)list->real->real) (p:(real)list)
               ((real_add:real->real->real) (a:real) (x:real)) =
               (real_add:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (a:real))
               ((real_mul:real->real->real) (x:real)
               ((poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))
               ((real_add:real->real->real) (a:real) (y:real))))) [32]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:real") MP_TAC)),21,22;
      ((real_lt:real->real->bool)
       ((real_add:real->real->real) (a:real) (x:real))
       (a:real)
       ==> (?(x':real).
                (real_lt:real->real->bool)
                ((real_add:real->real->real) (a:real) (x:real))
                (x':real) /\
                (real_lt:real->real->bool) (x':real) (a:real) /\
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list) (a:real))
                ((poly:(real)list->real->real) (p:(real)list)
                ((real_add:real->real->real) (a:real) (x:real))) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (a:real)
                ((real_add:real->real->real) (a:real) (x:real)))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (x':real))))
      ==> (?(y:real).
               (real_le:real->real->bool)
               ((real_abs:real->real) (y:real))
               ((real_abs:real->real) (x:real)) /\
               (poly:(real)list->real->real) (p:(real)list)
               ((real_add:real->real->real) (a:real) (x:real)) =
               (real_add:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (a:real))
               ((real_mul:real->real->real) (x:real)
               ((poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))
               ((real_add:real->real->real) (a:real) (y:real))))) [33]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_ARITH (parse_term "a + x < a <=> &0 < --x")]),21,32;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "p:real list"; parse_term "a + x"; parse_term "a:real"]
     POLY_MVT)),21,33;
  qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
  (SPEC (parse_term "x:real") REAL_LT_NEGTOTAL)),3,6,20;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

let POLY_ADD_RZERO = Miz3_inline.prove
 (`!p. poly (p ++ []) = poly p`,
  ("@binding:Library/poly.ml:286:4:POLY_ADD_RZERO:0", {miz|!(p:(real)list).
    (poly:(real)list->real->real)
    ((poly_add:(real)list->(real)list->(real)list) (p:(real)list) []) =
    (poly:(real)list->real->real) (p:(real)list) [1] by REWRITE_TAC [FUN_EQ_THM; POLY_ADD; poly; REAL_ADD_RID];
|miz}));;

let POLY_MUL_ASSOC = Miz3_inline.prove
 (`!p q r. poly (p ** (q ** r)) = poly ((p ** q) ** r)`,
  ("@binding:Library/poly.ml:290:4:POLY_MUL_ASSOC:0", {miz|!(p:(real)list) (q:(real)list) (r:(real)list).
    (poly:(real)list->real->real)
    ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
    ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
    (r:(real)list))) =
    (poly:(real)list->real->real)
    ((poly_mul:(real)list->(real)list->(real)list)
     ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
     (q:(real)list))
    (r:(real)list)) [1] by REWRITE_TAC [FUN_EQ_THM; POLY_MUL; REAL_MUL_ASSOC];
|miz}));;

let POLY_EXP_ADD = Miz3_inline.prove
 (`!d n p. poly(p exp (n + d)) = poly(p exp n ** p exp d)`,
  ("@binding:Library/poly.ml:294:4:POLY_EXP_ADD:0", {miz|!(d:num) (n:num) (p:(real)list).
    (poly:(real)list->real->real)
    ((poly_exp:(real)list->num->(real)list) (p:(real)list)
    ((n:num) + (d:num))) =
    (poly:(real)list->real->real)
    ((poly_mul:(real)list->(real)list->(real)list)
     ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num))
    ((poly_exp:(real)list->num->(real)list) (p:(real)list) (d:num))) [1]
proof
  !(n:num) (p:(real)list) (x:real).
      (poly:(real)list->real->real)
      ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num))
      (x:real) =
      (real_mul:real->real->real)
      ((poly:(real)list->real->real)
       ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num))
      (x:real))
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)0))) [2]
    by REAL_ARITH_TAC;
  !(n:num) (p:(real)list) (x:real).
      (poly:(real)list->real->real)
      ((poly_exp:(real)list->num->(real)list) (p:(real)list)
      ((n:num) + 0))
      (x:real) =
      (real_mul:real->real->real)
      ((poly:(real)list->real->real)
       ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num))
      (x:real))
      ((poly:(real)list->real->real)
       ((poly_exp:(real)list->num->(real)list) (p:(real)list) 0)
      (x:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [POLY_MUL; ADD_CLAUSES; poly_exp; poly]),2;
  !(d:num).
      (!(n:num) (p:(real)list) (x:real).
           (poly:(real)list->real->real)
           ((poly_exp:(real)list->num->(real)list) (p:(real)list)
           ((n:num) + (d:num)))
           (x:real) =
           (real_mul:real->real->real)
           ((poly:(real)list->real->real)
            ((poly_exp:(real)list->num->(real)list) (p:(real)list)
            (n:num))
           (x:real))
           ((poly:(real)list->real->real)
            ((poly_exp:(real)list->num->(real)list) (p:(real)list)
            (d:num))
           (x:real)))
      ==> (!(n:num) (p:(real)list) (x:real).
               (poly:(real)list->real->real)
               ((poly_exp:(real)list->num->(real)list) (p:(real)list)
               ((n:num) + (SUC:num->num) (d:num)))
               (x:real) =
               (real_mul:real->real->real)
               ((poly:(real)list->real->real)
                ((poly_exp:(real)list->num->(real)list) (p:(real)list)
                (n:num))
               (x:real))
               ((poly:(real)list->real->real)
                ((poly_exp:(real)list->num->(real)list) (p:(real)list)
                ((SUC:num->num) (d:num)))
               (x:real))) [4]
  proof
    let d be num;
    assume !(n:num) (p:(real)list) (x:real).
               (poly:(real)list->real->real)
               ((poly_exp:(real)list->num->(real)list) (p:(real)list)
               ((n:num) + (d:num)))
               (x:real) =
               (real_mul:real->real->real)
               ((poly:(real)list->real->real)
                ((poly_exp:(real)list->num->(real)list) (p:(real)list)
                (n:num))
               (x:real))
               ((poly:(real)list->real->real)
                ((poly_exp:(real)list->num->(real)list) (p:(real)list)
                (d:num))
               (x:real)) [5];
    !(n:num) (p:(real)list) (x:real).
        (real_mul:real->real->real)
        ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((real_mul:real->real->real)
         ((poly:(real)list->real->real)
          ((poly_exp:(real)list->num->(real)list) (p:(real)list)
          (n:num))
         (x:real))
        ((poly:(real)list->real->real)
         ((poly_exp:(real)list->num->(real)list) (p:(real)list)
         (d:num))
        (x:real))) =
        (real_mul:real->real->real)
        ((poly:(real)list->real->real)
         ((poly_exp:(real)list->num->(real)list) (p:(real)list)
         (n:num))
        (x:real))
        ((real_mul:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((poly:(real)list->real->real)
         ((poly_exp:(real)list->num->(real)list) (p:(real)list)
         (d:num))
        (x:real))) [6] by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [POLY_MUL; ADD_CLAUSES; poly_exp; poly]),5,6;
  !(d:num) (n:num) (p:(real)list) (x:real).
      (poly:(real)list->real->real)
      ((poly_exp:(real)list->num->(real)list) (p:(real)list)
      ((n:num) + (d:num)))
      (x:real) =
      (real_mul:real->real->real)
      ((poly:(real)list->real->real)
       ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num))
      (x:real))
      ((poly:(real)list->real->real)
       ((poly_exp:(real)list->num->(real)list) (p:(real)list) (d:num))
      (x:real)) [7] by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_MUL]),7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas for derivatives.                                                   *)
(* ------------------------------------------------------------------------- *)

let POLY_DIFF_AUX_ADD = Miz3_inline.prove
 (`!p1 p2 n. poly (poly_diff_aux n (p1 ++ p2)) =
             poly (poly_diff_aux n p1 ++ poly_diff_aux n p2)`,
  ("@binding:Library/poly.ml:304:4:POLY_DIFF_AUX_ADD:0", {miz|!(p1:(real)list) (p2:(real)list) (n:num).
    (poly:(real)list->real->real)
    ((poly_diff_aux:num->(real)list->(real)list) (n:num)
    ((poly_add:(real)list->(real)list->(real)list) (p1:(real)list)
    (p2:(real)list))) =
    (poly:(real)list->real->real)
    ((poly_add:(real)list->(real)list->(real)list)
     ((poly_diff_aux:num->(real)list->(real)list) (n:num)
     (p1:(real)list))
    ((poly_diff_aux:num->(real)list->(real)list) (n:num)
    (p2:(real)list))) [1]
proof
  !(h:real) (h':real) (t:(real)list) (t':(real)list).
      (!(n:num).
           (poly:(real)list->real->real)
           ((poly_diff_aux:num->(real)list->(real)list) (n:num)
           (if (t':(real)list) = []
            then (CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list)
            else (CONS:real->(real)list->(real)list)
                 ((real_add:real->real->real) (h:real)
                 ((HD:(real)list->real) (t':(real)list)))
                 ((poly_add:(real)list->(real)list->(real)list)
                  (t:(real)list)
                 ((TL:(real)list->(real)list) (t':(real)list))))) =
           (poly:(real)list->real->real)
           (if (poly_diff_aux:num->(real)list->(real)list) (n:num)
               (t':(real)list) =
               []
            then (CONS:real->(real)list->(real)list)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 (h:real))
                 ((poly_diff_aux:num->(real)list->(real)list)
                  ((SUC:num->num) (n:num))
                 (t:(real)list))
            else (CONS:real->(real)list->(real)list)
                 ((real_add:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(n:num))
                  (h:real))
                 ((HD:(real)list->real)
                 ((poly_diff_aux:num->(real)list->(real)list) (n:num)
                 (t':(real)list))))
                 ((poly_add:(real)list->(real)list->(real)list)
                  ((poly_diff_aux:num->(real)list->(real)list)
                   ((SUC:num->num) (n:num))
                  (t:(real)list))
                 ((TL:(real)list->(real)list)
                 ((poly_diff_aux:num->(real)list->(real)list) (n:num)
                 (t':(real)list))))))
      ==> (!(p2:(real)list) (n:num).
               (poly:(real)list->real->real)
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               ((poly_add:(real)list->(real)list->(real)list)
                (t:(real)list)
               (p2:(real)list))) =
               (poly:(real)list->real->real)
               ((poly_add:(real)list->(real)list->(real)list)
                ((poly_diff_aux:num->(real)list->(real)list) (n:num)
                (t:(real)list))
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               (p2:(real)list))))
      ==> (!(n:num).
               (poly:(real)list->real->real)
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               (if (CONS:real->(real)list->(real)list) (h':real)
                   (t':(real)list) =
                   []
                then (CONS:real->(real)list->(real)list) (h:real)
                     (t:(real)list)
                else (CONS:real->(real)list->(real)list)
                     ((real_add:real->real->real) (h:real)
                     ((HD:(real)list->real)
                     ((CONS:real->(real)list->(real)list) (h':real)
                     (t':(real)list))))
                     ((poly_add:(real)list->(real)list->(real)list)
                      (t:(real)list)
                     ((TL:(real)list->(real)list)
                     ((CONS:real->(real)list->(real)list) (h':real)
                     (t':(real)list)))))) =
               (poly:(real)list->real->real)
               (if (CONS:real->(real)list->(real)list)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)(n:num))
                   (h':real))
                   ((poly_diff_aux:num->(real)list->(real)list)
                    ((SUC:num->num) (n:num))
                   (t':(real)list)) =
                   []
                then (CONS:real->(real)list->(real)list)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)(n:num))
                     (h:real))
                     ((poly_diff_aux:num->(real)list->(real)list)
                      ((SUC:num->num) (n:num))
                     (t:(real)list))
                else (CONS:real->(real)list->(real)list)
                     ((real_add:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)(n:num))
                      (h:real))
                     ((HD:(real)list->real)
                     ((CONS:real->(real)list->(real)list)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)(n:num))
                      (h':real))
                     ((poly_diff_aux:num->(real)list->(real)list)
                      ((SUC:num->num) (n:num))
                     (t':(real)list)))))
                     ((poly_add:(real)list->(real)list->(real)list)
                      ((poly_diff_aux:num->(real)list->(real)list)
                       ((SUC:num->num) (n:num))
                      (t:(real)list))
                     ((TL:(real)list->(real)list)
                     ((CONS:real->(real)list->(real)list)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)(n:num))
                      (h':real))
                     ((poly_diff_aux:num->(real)list->(real)list)
                      ((SUC:num->num) (n:num))
                     (t':(real)list))))))) [2]
  proof
    let h h' be real;
    let t t' be (real)list;
    assume !(n:num).
               (poly:(real)list->real->real)
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               (if (t':(real)list) = []
                then (CONS:real->(real)list->(real)list) (h:real)
                     (t:(real)list)
                else (CONS:real->(real)list->(real)list)
                     ((real_add:real->real->real) (h:real)
                     ((HD:(real)list->real) (t':(real)list)))
                     ((poly_add:(real)list->(real)list->(real)list)
                      (t:(real)list)
                     ((TL:(real)list->(real)list) (t':(real)list))))) =
               (poly:(real)list->real->real)
               (if (poly_diff_aux:num->(real)list->(real)list) (n:num)
                   (t':(real)list) =
                   []
                then (CONS:real->(real)list->(real)list)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)(n:num))
                     (h:real))
                     ((poly_diff_aux:num->(real)list->(real)list)
                      ((SUC:num->num) (n:num))
                     (t:(real)list))
                else (CONS:real->(real)list->(real)list)
                     ((real_add:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)(n:num))
                      (h:real))
                     ((HD:(real)list->real)
                     ((poly_diff_aux:num->(real)list->(real)list)
                      (n:num)
                     (t':(real)list))))
                     ((poly_add:(real)list->(real)list->(real)list)
                      ((poly_diff_aux:num->(real)list->(real)list)
                       ((SUC:num->num) (n:num))
                      (t:(real)list))
                     ((TL:(real)list->(real)list)
                     ((poly_diff_aux:num->(real)list->(real)list)
                      (n:num)
                     (t':(real)list))))) [3];
    assume !(p2:(real)list) (n:num).
               (poly:(real)list->real->real)
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               ((poly_add:(real)list->(real)list->(real)list)
                (t:(real)list)
               (p2:(real)list))) =
               (poly:(real)list->real->real)
               ((poly_add:(real)list->(real)list->(real)list)
                ((poly_diff_aux:num->(real)list->(real)list) (n:num)
                (t:(real)list))
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               (p2:(real)list))) [4];
    !(n:num) (x:real).
        (real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_add:real->real->real) (h:real) (h':real)))
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real)
         ((poly_add:(real)list->(real)list->(real)list)
          ((poly_diff_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list))
         ((poly_diff_aux:num->(real)list->(real)list)
          ((SUC:num->num) (n:num))
         (t':(real)list)))
        (x:real))) =
        (real_add:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
         (h:real))
        ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        (h':real)))
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real)
         ((poly_add:(real)list->(real)list->(real)list)
          ((poly_diff_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list))
         ((poly_diff_aux:num->(real)list->(real)list)
          ((SUC:num->num) (n:num))
         (t':(real)list)))
        (x:real))) [5] by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [poly_diff_aux; FUN_EQ_THM; poly; NOT_CONS_NIL; HD; TL]),4,3,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REPEAT (then_ LIST_INDUCT_TAC (REWRITE_TAC [poly_diff_aux; poly_add]))),2;
|miz}));;

let POLY_DIFF_AUX_CMUL = Miz3_inline.prove
 (`!p c n. poly (poly_diff_aux n (c ## p)) =
           poly (c ## poly_diff_aux n p)`,
  ("@binding:Library/poly.ml:311:4:POLY_DIFF_AUX_CMUL:0", {miz|!(p:(real)list) (c:real) (n:num).
    (poly:(real)list->real->real)
    ((poly_diff_aux:num->(real)list->(real)list) (n:num)
    ((poly_cmul:real->(real)list->(real)list) (c:real) (p:(real)list))) =
    (poly:(real)list->real->real)
    ((poly_cmul:real->(real)list->(real)list) (c:real)
    ((poly_diff_aux:num->(real)list->(real)list) (n:num)
    (p:(real)list))) [1]
proof
  !(c:real) (n:num).
      (poly:(real)list->real->real)
      ((poly_diff_aux:num->(real)list->(real)list) (n:num)
      ((poly_cmul:real->(real)list->(real)list) (c:real) [])) =
      (poly:(real)list->real->real)
      ((poly_cmul:real->(real)list->(real)list) (c:real)
      ((poly_diff_aux:num->(real)list->(real)list) (n:num) [])) [2]
    by ASM_REWRITE_TAC [FUN_EQ_THM; poly; poly_diff_aux; poly_cmul; REAL_MUL_AC];
  !(h:real) (t:(real)list).
      (!(c:real) (n:num).
           (poly:(real)list->real->real)
           ((poly_diff_aux:num->(real)list->(real)list) (n:num)
           ((poly_cmul:real->(real)list->(real)list) (c:real)
           (t:(real)list))) =
           (poly:(real)list->real->real)
           ((poly_cmul:real->(real)list->(real)list) (c:real)
           ((poly_diff_aux:num->(real)list->(real)list) (n:num)
           (t:(real)list))))
      ==> (!(c:real) (n:num).
               (poly:(real)list->real->real)
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               ((poly_cmul:real->(real)list->(real)list) (c:real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))) =
               (poly:(real)list->real->real)
               ((poly_cmul:real->(real)list->(real)list) (c:real)
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(c:real) (n:num).
               (poly:(real)list->real->real)
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               ((poly_cmul:real->(real)list->(real)list) (c:real)
               (t:(real)list))) =
               (poly:(real)list->real->real)
               ((poly_cmul:real->(real)list->(real)list) (c:real)
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               (t:(real)list))) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [FUN_EQ_THM; poly; poly_diff_aux; poly_cmul; REAL_MUL_AC]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let POLY_DIFF_AUX_NEG = Miz3_inline.prove
 (`!p n.  poly (poly_diff_aux n (neg p)) =
          poly (neg (poly_diff_aux n p))`,
  ("@binding:Library/poly.ml:317:4:POLY_DIFF_AUX_NEG:0", {miz|!(p:(real)list) (n:num).
    (poly:(real)list->real->real)
    ((poly_diff_aux:num->(real)list->(real)list) (n:num)
    ((poly_neg:(real)list->(real)list) (p:(real)list))) =
    (poly:(real)list->real->real)
    ((poly_neg:(real)list->(real)list)
    ((poly_diff_aux:num->(real)list->(real)list) (n:num)
    (p:(real)list))) [1] by REWRITE_TAC [poly_neg; POLY_DIFF_AUX_CMUL];
|miz}));;

let POLY_DIFF_AUX_MUL_LEMMA = Miz3_inline.prove
 (`!p n. poly (poly_diff_aux (SUC n) p) = poly (poly_diff_aux n p ++ p)`,
  ("@binding:Library/poly.ml:322:4:POLY_DIFF_AUX_MUL_LEMMA:0", {miz|!(p:(real)list) (n:num).
    (poly:(real)list->real->real)
    ((poly_diff_aux:num->(real)list->(real)list)
     ((SUC:num->num) (n:num))
    (p:(real)list)) =
    (poly:(real)list->real->real)
    ((poly_add:(real)list->(real)list->(real)list)
     ((poly_diff_aux:num->(real)list->(real)list) (n:num)
     (p:(real)list))
    (p:(real)list)) [1]
proof
  !(n:num).
      (poly:(real)list->real->real)
      ((poly_diff_aux:num->(real)list->(real)list)
       ((SUC:num->num) (n:num))
      []) =
      (poly:(real)list->real->real)
      ((poly_add:(real)list->(real)list->(real)list)
       ((poly_diff_aux:num->(real)list->(real)list) (n:num) [])
      []) [2] by REWRITE_TAC [poly_diff_aux; poly_add; NOT_CONS_NIL];
  !(h:real) (t:(real)list).
      (!(n:num).
           (poly:(real)list->real->real)
           ((poly_diff_aux:num->(real)list->(real)list)
            ((SUC:num->num) (n:num))
           (t:(real)list)) =
           (poly:(real)list->real->real)
           ((poly_add:(real)list->(real)list->(real)list)
            ((poly_diff_aux:num->(real)list->(real)list) (n:num)
            (t:(real)list))
           (t:(real)list)))
      ==> (!(n:num).
               (poly:(real)list->real->real)
               ((poly_diff_aux:num->(real)list->(real)list)
                ((SUC:num->num) (n:num))
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))) =
               (poly:(real)list->real->real)
               ((poly_add:(real)list->(real)list->(real)list)
                ((poly_diff_aux:num->(real)list->(real)list) (n:num)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)))
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(n:num).
               (poly:(real)list->real->real)
               ((poly_diff_aux:num->(real)list->(real)list)
                ((SUC:num->num) (n:num))
               (t:(real)list)) =
               (poly:(real)list->real->real)
               ((poly_add:(real)list->(real)list->(real)list)
                ((poly_diff_aux:num->(real)list->(real)list) (n:num)
                (t:(real)list))
               (t:(real)list)) [4];
    !(n:num) (x:real).
        (real_add:real->real->real)
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((SUC:num->num) (n:num)))
        (h:real))
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real)
         ((poly_add:(real)list->(real)list->(real)list)
          ((poly_diff_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list))
         (t:(real)list))
        (x:real))) =
        (real_add:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
         (h:real))
        (h:real))
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real)
         ((poly_add:(real)list->(real)list->(real)list)
          ((poly_diff_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list))
         (t:(real)list))
        (x:real))) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [GSYM REAL_OF_NUM_SUC; REAL_ADD_RDISTRIB; REAL_MUL_LID]),4;
    !(n:num).
        (poly:(real)list->real->real)
        ((CONS:real->(real)list->(real)list)
         ((real_mul:real->real->real)
          ((real_of_num:num->real)((SUC:num->num) (n:num)))
         (h:real))
        ((poly_diff_aux:num->(real)list->(real)list)
         ((SUC:num->num) ((SUC:num->num) (n:num)))
        (t:(real)list))) =
        (poly:(real)list->real->real)
        ((CONS:real->(real)list->(real)list)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
          (h:real))
         ((HD:(real)list->real)
         ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))))
        ((poly_add:(real)list->(real)list->(real)list)
         ((poly_diff_aux:num->(real)list->(real)list)
          ((SUC:num->num) (n:num))
         (t:(real)list))
        ((TL:(real)list->(real)list)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [HD; TL; poly; FUN_EQ_THM]),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly_diff_aux; poly_add; NOT_CONS_NIL]),4,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Final results for derivatives.                                            *)
(* ------------------------------------------------------------------------- *)

let POLY_DIFF_ADD = Miz3_inline.prove
 (`!p1 p2. poly (diff (p1 ++ p2)) =
           poly (diff p1  ++ diff p2)`,
  ("@binding:Library/poly.ml:332:4:POLY_DIFF_ADD:0", {miz|!(p1:(real)list) (p2:(real)list).
    (poly:(real)list->real->real)
    ((poly_diff:(real)list->(real)list)
    ((poly_add:(real)list->(real)list->(real)list) (p1:(real)list)
    (p2:(real)list))) =
    (poly:(real)list->real->real)
    ((poly_add:(real)list->(real)list->(real)list)
     ((poly_diff:(real)list->(real)list) (p1:(real)list))
    ((poly_diff:(real)list->(real)list) (p2:(real)list))) [1]
proof
  (poly:(real)list->real->real)
  ((poly_diff:(real)list->(real)list)
  ((poly_add:(real)list->(real)list->(real)list) [] [])) =
  (poly:(real)list->real->real)
  ((poly_add:(real)list->(real)list->(real)list)
   ((poly_diff:(real)list->(real)list) [])
  ((poly_diff:(real)list->(real)list) [])) [2]
    by REWRITE_TAC [poly_add; poly_diff; NOT_CONS_NIL; POLY_ADD_RZERO];
  !(h:real) (t:(real)list).
      (poly:(real)list->real->real)
      ((poly_diff:(real)list->(real)list)
      ((poly_add:(real)list->(real)list->(real)list) [] (t:(real)list))) =
      (poly:(real)list->real->real)
      ((poly_add:(real)list->(real)list->(real)list)
       ((poly_diff:(real)list->(real)list) [])
      ((poly_diff:(real)list->(real)list) (t:(real)list)))
      ==> (poly:(real)list->real->real)
          ((poly_diff:(real)list->(real)list)
          ((poly_add:(real)list->(real)list->(real)list) []
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))) =
          (poly:(real)list->real->real)
          ((poly_add:(real)list->(real)list->(real)list)
           ((poly_diff:(real)list->(real)list) [])
          ((poly_diff:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume (poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list)
           ((poly_add:(real)list->(real)list->(real)list) []
           (t:(real)list))) =
           (poly:(real)list->real->real)
           ((poly_add:(real)list->(real)list->(real)list)
            ((poly_diff:(real)list->(real)list) [])
           ((poly_diff:(real)list->(real)list) (t:(real)list))) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [poly_add; poly_diff; NOT_CONS_NIL; POLY_ADD_RZERO]),4;
  !(h:real) (t:(real)list).
      (!(p2:(real)list).
           (poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list)
           ((poly_add:(real)list->(real)list->(real)list)
            (t:(real)list)
           (p2:(real)list))) =
           (poly:(real)list->real->real)
           ((poly_add:(real)list->(real)list->(real)list)
            ((poly_diff:(real)list->(real)list) (t:(real)list))
           ((poly_diff:(real)list->(real)list) (p2:(real)list))))
      ==> (poly:(real)list->real->real)
          ((poly_diff:(real)list->(real)list)
          ((poly_add:(real)list->(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list))
          [])) =
          (poly:(real)list->real->real)
          ((poly_add:(real)list->(real)list->(real)list)
           ((poly_diff:(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)))
          ((poly_diff:(real)list->(real)list) [])) [5]
  proof
    let h be real;
    let t be (real)list;
    assume !(p2:(real)list).
               (poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list)
               ((poly_add:(real)list->(real)list->(real)list)
                (t:(real)list)
               (p2:(real)list))) =
               (poly:(real)list->real->real)
               ((poly_add:(real)list->(real)list->(real)list)
                ((poly_diff:(real)list->(real)list) (t:(real)list))
               ((poly_diff:(real)list->(real)list) (p2:(real)list))) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [poly_add; poly_diff; NOT_CONS_NIL; POLY_ADD_RZERO]),6;
  !(h:real) (h':real) (t:(real)list) (t':(real)list).
      (poly:(real)list->real->real)
      ((poly_diff:(real)list->(real)list)
      ((poly_add:(real)list->(real)list->(real)list)
       ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
      (t':(real)list))) =
      (poly:(real)list->real->real)
      ((poly_add:(real)list->(real)list->(real)list)
       ((poly_diff:(real)list->(real)list)
       ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
      ((poly_diff:(real)list->(real)list) (t':(real)list)))
      ==> (!(p2:(real)list).
               (poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list)
               ((poly_add:(real)list->(real)list->(real)list)
                (t:(real)list)
               (p2:(real)list))) =
               (poly:(real)list->real->real)
               ((poly_add:(real)list->(real)list->(real)list)
                ((poly_diff:(real)list->(real)list) (t:(real)list))
               ((poly_diff:(real)list->(real)list) (p2:(real)list))))
      ==> (poly:(real)list->real->real)
          ((poly_diff:(real)list->(real)list)
          ((poly_add:(real)list->(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list))
          ((CONS:real->(real)list->(real)list) (h':real)
          (t':(real)list)))) =
          (poly:(real)list->real->real)
          ((poly_add:(real)list->(real)list->(real)list)
           ((poly_diff:(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)))
          ((poly_diff:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h':real)
          (t':(real)list)))) [7]
  proof
    let h h' be real;
    let t t' be (real)list;
    assume (poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list)
           ((poly_add:(real)list->(real)list->(real)list)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list))
           (t':(real)list))) =
           (poly:(real)list->real->real)
           ((poly_add:(real)list->(real)list->(real)list)
            ((poly_diff:(real)list->(real)list)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)))
           ((poly_diff:(real)list->(real)list) (t':(real)list))) [8];
    assume !(p2:(real)list).
               (poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list)
               ((poly_add:(real)list->(real)list->(real)list)
                (t:(real)list)
               (p2:(real)list))) =
               (poly:(real)list->real->real)
               ((poly_add:(real)list->(real)list->(real)list)
                ((poly_diff:(real)list->(real)list) (t:(real)list))
               ((poly_diff:(real)list->(real)list) (p2:(real)list))) [9];
    (poly:(real)list->real->real)
    ((poly_diff_aux:num->(real)list->(real)list) 1
    ((TL:(real)list->(real)list)
    ((CONS:real->(real)list->(real)list)
     ((real_add:real->real->real) (h:real)
     ((HD:(real)list->real)
     ((CONS:real->(real)list->(real)list) (h':real) (t':(real)list))))
    ((poly_add:(real)list->(real)list->(real)list) (t:(real)list)
    ((TL:(real)list->(real)list)
    ((CONS:real->(real)list->(real)list) (h':real) (t':(real)list))))))) =
    (poly:(real)list->real->real)
    ((poly_add:(real)list->(real)list->(real)list)
     ((poly_diff_aux:num->(real)list->(real)list) 1
     ((TL:(real)list->(real)list)
     ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))))
    ((poly_diff_aux:num->(real)list->(real)list) 1
    ((TL:(real)list->(real)list)
    ((CONS:real->(real)list->(real)list) (h':real) (t':(real)list))))) [10]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [HD; TL; POLY_DIFF_AUX_ADD]),9,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [poly_add; poly_diff; NOT_CONS_NIL; POLY_ADD_RZERO]),9,8,10;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT LIST_INDUCT_TAC),2,3,5,7;
|miz}));;

let POLY_DIFF_CMUL = Miz3_inline.prove
 (`!p c. poly (diff (c ## p)) = poly (c ## diff p)`,
  ("@binding:Library/poly.ml:339:4:POLY_DIFF_CMUL:0", {miz|!(p:(real)list) (c:real).
    (poly:(real)list->real->real)
    ((poly_diff:(real)list->(real)list)
    ((poly_cmul:real->(real)list->(real)list) (c:real) (p:(real)list))) =
    (poly:(real)list->real->real)
    ((poly_cmul:real->(real)list->(real)list) (c:real)
    ((poly_diff:(real)list->(real)list) (p:(real)list))) [1]
proof
  !(c:real).
      (poly:(real)list->real->real)
      ((poly_diff:(real)list->(real)list)
      ((poly_cmul:real->(real)list->(real)list) (c:real) [])) =
      (poly:(real)list->real->real)
      ((poly_cmul:real->(real)list->(real)list) (c:real)
      ((poly_diff:(real)list->(real)list) [])) [2]
    by REWRITE_TAC [poly_diff; poly_cmul];
  !(h:real) (t:(real)list).
      (!(c:real).
           (poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list)
           ((poly_cmul:real->(real)list->(real)list) (c:real)
           (t:(real)list))) =
           (poly:(real)list->real->real)
           ((poly_cmul:real->(real)list->(real)list) (c:real)
           ((poly_diff:(real)list->(real)list) (t:(real)list))))
      ==> (!(c:real).
               (poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list)
               ((poly_cmul:real->(real)list->(real)list) (c:real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))) =
               (poly:(real)list->real->real)
               ((poly_cmul:real->(real)list->(real)list) (c:real)
               ((poly_diff:(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(c:real).
               (poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list)
               ((poly_cmul:real->(real)list->(real)list) (c:real)
               (t:(real)list))) =
               (poly:(real)list->real->real)
               ((poly_cmul:real->(real)list->(real)list) (c:real)
               ((poly_diff:(real)list->(real)list) (t:(real)list))) [4];
    !(c:real).
        (poly:(real)list->real->real)
        (if (CONS:real->(real)list->(real)list)
            ((real_mul:real->real->real) (c:real) (h:real))
            ((poly_cmul:real->(real)list->(real)list) (c:real)
            (t:(real)list)) =
            []
         then []
         else (poly_diff_aux:num->(real)list->(real)list) 1
              ((TL:(real)list->(real)list)
              ((CONS:real->(real)list->(real)list)
               ((real_mul:real->real->real) (c:real) (h:real))
              ((poly_cmul:real->(real)list->(real)list) (c:real)
              (t:(real)list))))) =
        (poly:(real)list->real->real)
        ((poly_cmul:real->(real)list->(real)list) (c:real)
        (if (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            []
         then []
         else (poly_diff_aux:num->(real)list->(real)list) 1
              ((TL:(real)list->(real)list)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list))))) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [NOT_CONS_NIL; HD; TL; POLY_DIFF_AUX_CMUL]),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly_diff; poly_cmul]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let POLY_DIFF_NEG = Miz3_inline.prove
 (`!p. poly (diff (neg p)) = poly (neg (diff p))`,
  ("@binding:Library/poly.ml:344:4:POLY_DIFF_NEG:0", {miz|!(p:(real)list).
    (poly:(real)list->real->real)
    ((poly_diff:(real)list->(real)list)
    ((poly_neg:(real)list->(real)list) (p:(real)list))) =
    (poly:(real)list->real->real)
    ((poly_neg:(real)list->(real)list)
    ((poly_diff:(real)list->(real)list) (p:(real)list))) [1] by REWRITE_TAC [poly_neg; POLY_DIFF_CMUL];
|miz}));;

let POLY_DIFF_MUL_LEMMA = Miz3_inline.prove
 (`!t h. poly (diff (CONS h t)) =
         poly (CONS (&0) (diff t) ++ t)`,
  ("@binding:Library/poly.ml:348:4:POLY_DIFF_MUL_LEMMA:0", {miz|!(t:(real)list) (h:real).
    (poly:(real)list->real->real)
    ((poly_diff:(real)list->(real)list)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
    (poly:(real)list->real->real)
    ((poly_add:(real)list->(real)list->(real)list)
     ((CONS:real->(real)list->(real)list) ((real_of_num:num->real)0)
     ((poly_diff:(real)list->(real)list) (t:(real)list)))
    (t:(real)list)) [1]
proof
  (poly:(real)list->real->real) [] =
  (poly:(real)list->real->real)
  ((poly_add:(real)list->(real)list->(real)list)
   [(real_of_num:num->real)0]
  []) [2]
    by REWRITE_TAC [FUN_EQ_THM; poly; poly_add; REAL_MUL_RZERO; REAL_ADD_LID];
  (((!) :(real->bool)->bool)
   (\(h :real).
    ((((=) :(real->real)->(real->real)->bool)
      ((poly :(real)list->real->real)
       (((poly_diff_aux :num->(real)list->(real)list)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
        ((TL :(real)list->(real)list)
         (((CONS :real->(real)list->(real)list) (h :real))
          (NIL :(real)list))))))
     ((poly :(real)list->real->real)
      (((poly_add :(real)list->(real)list->(real)list)
        (((CONS :real->(real)list->(real)list)
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
         ((((COND :bool->(real)list->(real)list->(real)list)
            ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
             (NIL :(real)list))) (NIL :(real)list))
          (((poly_diff_aux :num->(real)list->(real)list)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((TL :(real)list->(real)list) (NIL :(real)list))))))
       (NIL :(real)list)))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly_diff_aux; NOT_CONS_NIL; HD; TL]),2;
  !(h:real) (t:(real)list).
      (!(h:real).
           (poly:(real)list->real->real)
           ((poly_diff_aux:num->(real)list->(real)list) 1
           ((TL:(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)))) =
           (poly:(real)list->real->real)
           ((poly_add:(real)list->(real)list->(real)list)
            ((CONS:real->(real)list->(real)list)
             ((real_of_num:num->real)0)
            (if (t:(real)list) = []
             then []
             else (poly_diff_aux:num->(real)list->(real)list) 1
                  ((TL:(real)list->(real)list) (t:(real)list))))
           (t:(real)list)))
      ==> (!(h':real).
               (poly:(real)list->real->real)
               ((poly_diff_aux:num->(real)list->(real)list) 1
               ((TL:(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h':real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))))) =
               (poly:(real)list->real->real)
               ((poly_add:(real)list->(real)list->(real)list)
                ((CONS:real->(real)list->(real)list)
                 ((real_of_num:num->real)0)
                (if (CONS:real->(real)list->(real)list) (h:real)
                    (t:(real)list) =
                    []
                 then []
                 else (poly_diff_aux:num->(real)list->(real)list) 1
                      ((TL:(real)list->(real)list)
                      ((CONS:real->(real)list->(real)list) (h:real)
                      (t:(real)list)))))
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))) [4]
  proof
    let h be real;
    let t be (real)list;
    assume !(h:real).
               (poly:(real)list->real->real)
               ((poly_diff_aux:num->(real)list->(real)list) 1
               ((TL:(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))) =
               (poly:(real)list->real->real)
               ((poly_add:(real)list->(real)list->(real)list)
                ((CONS:real->(real)list->(real)list)
                 ((real_of_num:num->real)0)
                (if (t:(real)list) = []
                 then []
                 else (poly_diff_aux:num->(real)list->(real)list) 1
                      ((TL:(real)list->(real)list) (t:(real)list))))
               (t:(real)list)) [5];
    !(x:real).
        (real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)1)
        (h:real))
        ((real_mul:real->real->real) (x:real)
        ((real_add:real->real->real)
         ((poly:(real)list->real->real)
          ((poly_diff_aux:num->(real)list->(real)list) 1
          (t:(real)list))
         (x:real))
        ((poly:(real)list->real->real) (t:(real)list) (x:real)))) =
        (real_add:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real)
         ((poly_diff_aux:num->(real)list->(real)list) 1 (t:(real)list))
        (x:real))))
        ((real_add:real->real->real) (h:real)
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real) (t:(real)list) (x:real)))) [6]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),5;
    (poly:(real)list->real->real)
    ((CONS:real->(real)list->(real)list)
     ((real_mul:real->real->real) ((real_of_num:num->real)1) (h:real))
    ((poly_diff_aux:num->(real)list->(real)list) ((SUC:num->num) 1)
    (t:(real)list))) =
    (poly:(real)list->real->real)
    ((poly_add:(real)list->(real)list->(real)list)
     ((CONS:real->(real)list->(real)list) ((real_of_num:num->real)0)
     ((poly_diff_aux:num->(real)list->(real)list) 1 (t:(real)list)))
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FUN_EQ_THM; poly; POLY_DIFF_AUX_MUL_LEMMA; POLY_ADD]),5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly_diff_aux; NOT_CONS_NIL; HD; TL]),5,7;
  !(t:(real)list) (h:real).
      (poly:(real)list->real->real)
      ((poly_diff_aux:num->(real)list->(real)list) 1
      ((TL:(real)list->(real)list)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))) =
      (poly:(real)list->real->real)
      ((poly_add:(real)list->(real)list->(real)list)
       ((CONS:real->(real)list->(real)list) ((real_of_num:num->real)0)
       (if (t:(real)list) = []
        then []
        else (poly_diff_aux:num->(real)list->(real)list) 1
             ((TL:(real)list->(real)list) (t:(real)list))))
      (t:(real)list)) [8]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly_diff; NOT_CONS_NIL]),8;
|miz}));;

let POLY_DIFF_MUL = Miz3_inline.prove
 (`!p1 p2. poly (diff (p1 ** p2)) =
           poly (p1 ** diff p2 ++ diff p1 ** p2)`,
  ("@binding:Library/poly.ml:357:4:POLY_DIFF_MUL:0", {miz|!(p1:(real)list) (p2:(real)list).
    (poly:(real)list->real->real)
    ((poly_diff:(real)list->(real)list)
    ((poly_mul:(real)list->(real)list->(real)list) (p1:(real)list)
    (p2:(real)list))) =
    (poly:(real)list->real->real)
    ((poly_add:(real)list->(real)list->(real)list)
     ((poly_mul:(real)list->(real)list->(real)list) (p1:(real)list)
     ((poly_diff:(real)list->(real)list) (p2:(real)list)))
    ((poly_mul:(real)list->(real)list->(real)list)
     ((poly_diff:(real)list->(real)list) (p1:(real)list))
    (p2:(real)list))) [1]
proof
  !(p2:(real)list).
      (poly:(real)list->real->real)
      ((poly_diff:(real)list->(real)list) []) =
      (poly:(real)list->real->real)
      ((poly_add:(real)list->(real)list->(real)list) []
      ((poly_mul:(real)list->(real)list->(real)list)
       ((poly_diff:(real)list->(real)list) [])
      (p2:(real)list))) [2]
    by REWRITE_TAC [poly_diff; poly_add; poly_mul];
  !(p2:(real)list).
      (poly:(real)list->real->real)
      ((poly_diff:(real)list->(real)list)
      ((poly_mul:(real)list->(real)list->(real)list) []
      (p2:(real)list))) =
      (poly:(real)list->real->real)
      ((poly_add:(real)list->(real)list->(real)list)
       ((poly_mul:(real)list->(real)list->(real)list) []
       ((poly_diff:(real)list->(real)list) (p2:(real)list)))
      ((poly_mul:(real)list->(real)list->(real)list)
       ((poly_diff:(real)list->(real)list) [])
      (p2:(real)list))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly_mul]),2;
  !(h:real) (t:(real)list).
      (!(p2:(real)list).
           (poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list)
           ((poly_mul:(real)list->(real)list->(real)list)
            (t:(real)list)
           (p2:(real)list))) =
           (poly:(real)list->real->real)
           ((poly_add:(real)list->(real)list->(real)list)
            ((poly_mul:(real)list->(real)list->(real)list)
             (t:(real)list)
            ((poly_diff:(real)list->(real)list) (p2:(real)list)))
           ((poly_mul:(real)list->(real)list->(real)list)
            ((poly_diff:(real)list->(real)list) (t:(real)list))
           (p2:(real)list))))
      ==> (!(p2:(real)list).
               (poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list)
               ((poly_mul:(real)list->(real)list->(real)list)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))
               (p2:(real)list))) =
               (poly:(real)list->real->real)
               ((poly_add:(real)list->(real)list->(real)list)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list))
                ((poly_diff:(real)list->(real)list) (p2:(real)list)))
               ((poly_mul:(real)list->(real)list->(real)list)
                ((poly_diff:(real)list->(real)list)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)))
               (p2:(real)list)))) [4]
  proof
    let h be real;
    let t be (real)list;
    assume !(p2:(real)list).
               (poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list)
               ((poly_mul:(real)list->(real)list->(real)list)
                (t:(real)list)
               (p2:(real)list))) =
               (poly:(real)list->real->real)
               ((poly_add:(real)list->(real)list->(real)list)
                ((poly_mul:(real)list->(real)list->(real)list)
                 (t:(real)list)
                ((poly_diff:(real)list->(real)list) (p2:(real)list)))
               ((poly_mul:(real)list->(real)list->(real)list)
                ((poly_diff:(real)list->(real)list) (t:(real)list))
               (p2:(real)list))) [5];
    !(p2:(real)list).
        (poly:(real)list->real->real)
        ((poly_diff:(real)list->(real)list)
        (if (t:(real)list) = []
         then (poly_cmul:real->(real)list->(real)list) (h:real)
              (p2:(real)list)
         else (poly_add:(real)list->(real)list->(real)list)
              ((poly_cmul:real->(real)list->(real)list) (h:real)
              (p2:(real)list))
              ((CONS:real->(real)list->(real)list)
               ((real_of_num:num->real)0)
              ((poly_mul:(real)list->(real)list->(real)list)
               (t:(real)list)
              (p2:(real)list))))) =
        (poly:(real)list->real->real)
        ((poly_add:(real)list->(real)list->(real)list)
         (if (t:(real)list) = []
          then (poly_cmul:real->(real)list->(real)list) (h:real)
               ((poly_diff:(real)list->(real)list) (p2:(real)list))
          else (poly_add:(real)list->(real)list->(real)list)
               ((poly_cmul:real->(real)list->(real)list) (h:real)
               ((poly_diff:(real)list->(real)list) (p2:(real)list)))
               ((CONS:real->(real)list->(real)list)
                ((real_of_num:num->real)0)
               ((poly_mul:(real)list->(real)list->(real)list)
                (t:(real)list)
               ((poly_diff:(real)list->(real)list) (p2:(real)list)))))
        ((poly_mul:(real)list->(real)list->(real)list)
         ((poly_diff:(real)list->(real)list)
         ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
        (p2:(real)list))) [6]
    proof
      let p2 be (real)list;
      (t:(real)list) = []
      ==> (poly:(real)list->real->real)
          ((poly_diff:(real)list->(real)list)
          ((poly_cmul:real->(real)list->(real)list) (h:real)
          (p2:(real)list))) =
          (poly:(real)list->real->real)
          ((poly_add:(real)list->(real)list->(real)list)
           (if (T:bool)
            then (poly_cmul:real->(real)list->(real)list) (h:real)
                 ((poly_diff:(real)list->(real)list) (p2:(real)list))
            else (poly_add:(real)list->(real)list->(real)list)
                 ((poly_cmul:real->(real)list->(real)list) (h:real)
                 ((poly_diff:(real)list->(real)list) (p2:(real)list)))
                 ((CONS:real->(real)list->(real)list)
                  ((real_of_num:num->real)0)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  (t:(real)list)
                 ((poly_diff:(real)list->(real)list) (p2:(real)list)))))
          ((poly_mul:(real)list->(real)list->(real)list)
           ((poly_diff:(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)))
          (p2:(real)list))) [7]
      proof
        assume (t:(real)list) = [] [8];
        (poly:(real)list->real->real)
        ((poly_diff:(real)list->(real)list)
        ((poly_cmul:real->(real)list->(real)list) (h:real)
        (p2:(real)list))) =
        (poly:(real)list->real->real)
        ((poly_add:(real)list->(real)list->(real)list)
         ((poly_cmul:real->(real)list->(real)list) (h:real)
         ((poly_diff:(real)list->(real)list) (p2:(real)list)))
        ((poly_mul:(real)list->(real)list->(real)list) []
        (p2:(real)list))) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [poly_add; poly_mul; POLY_ADD_RZERO; POLY_DIFF_CMUL]),5,8;
        (poly:(real)list->real->real)
        ((poly_diff:(real)list->(real)list)
        ((poly_cmul:real->(real)list->(real)list) (h:real)
        (p2:(real)list))) =
        (poly:(real)list->real->real)
        ((poly_add:(real)list->(real)list->(real)list)
         ((poly_cmul:real->(real)list->(real)list) (h:real)
         ((poly_diff:(real)list->(real)list) (p2:(real)list)))
        ((poly_mul:(real)list->(real)list->(real)list)
         ((poly_diff:(real)list->(real)list) [(h:real)])
        (p2:(real)list))) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [POLY_DIFF_CLAUSES]),5,8,9;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,8,10;
      ~((t:(real)list) = [])
      ==> (poly:(real)list->real->real)
          ((poly_diff:(real)list->(real)list)
          ((poly_add:(real)list->(real)list->(real)list)
           ((poly_cmul:real->(real)list->(real)list) (h:real)
           (p2:(real)list))
          ((CONS:real->(real)list->(real)list)
           ((real_of_num:num->real)0)
          ((poly_mul:(real)list->(real)list->(real)list) (t:(real)list)
          (p2:(real)list))))) =
          (poly:(real)list->real->real)
          ((poly_add:(real)list->(real)list->(real)list)
           (if (F:bool)
            then (poly_cmul:real->(real)list->(real)list) (h:real)
                 ((poly_diff:(real)list->(real)list) (p2:(real)list))
            else (poly_add:(real)list->(real)list->(real)list)
                 ((poly_cmul:real->(real)list->(real)list) (h:real)
                 ((poly_diff:(real)list->(real)list) (p2:(real)list)))
                 ((CONS:real->(real)list->(real)list)
                  ((real_of_num:num->real)0)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  (t:(real)list)
                 ((poly_diff:(real)list->(real)list) (p2:(real)list)))))
          ((poly_mul:(real)list->(real)list->(real)list)
           ((poly_diff:(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)))
          (p2:(real)list))) [11]
      proof
        assume ~((t:(real)list) = []) [12];
        !(x:real).
            (real_add:real->real->real)
            ((poly:(real)list->real->real)
             ((poly_cmul:real->(real)list->(real)list) (h:real)
             ((poly_diff:(real)list->(real)list) (p2:(real)list)))
            (x:real))
            ((real_add:real->real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)0)
             ((real_mul:real->real->real) (x:real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real)
               ((poly:(real)list->real->real) (t:(real)list) (x:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p2:(real)list))
              (x:real)))
             ((real_mul:real->real->real)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (t:(real)list))
              (x:real))
             ((poly:(real)list->real->real) (p2:(real)list) (x:real))))))
            ((real_mul:real->real->real)
             ((poly:(real)list->real->real) (t:(real)list) (x:real))
            ((poly:(real)list->real->real) (p2:(real)list) (x:real)))) =
            (real_add:real->real->real)
            ((real_add:real->real->real)
             ((poly:(real)list->real->real)
              ((poly_cmul:real->(real)list->(real)list) (h:real)
              ((poly_diff:(real)list->(real)list) (p2:(real)list)))
             (x:real))
            ((real_add:real->real->real) ((real_of_num:num->real)0)
            ((real_mul:real->real->real) (x:real)
            ((real_mul:real->real->real)
             ((poly:(real)list->real->real) (t:(real)list) (x:real))
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p2:(real)list))
            (x:real))))))
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_add:real->real->real) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (t:(real)list))
              (x:real))))
             ((poly:(real)list->real->real) (t:(real)list) (x:real)))
            ((poly:(real)list->real->real) (p2:(real)list) (x:real))) [13]
          by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),5,12;
        !(x:real).
            (real_add:real->real->real)
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list)
             ((poly_cmul:real->(real)list->(real)list) (h:real)
             (p2:(real)list)))
            (x:real))
            ((real_add:real->real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)0)
             ((real_mul:real->real->real) (x:real)
             ((poly:(real)list->real->real)
              ((poly_diff:(real)list->(real)list)
              ((poly_mul:(real)list->(real)list->(real)list)
               (t:(real)list)
              (p2:(real)list)))
             (x:real))))
            ((real_mul:real->real->real)
             ((poly:(real)list->real->real) (t:(real)list) (x:real))
            ((poly:(real)list->real->real) (p2:(real)list) (x:real)))) =
            (real_add:real->real->real)
            ((real_add:real->real->real)
             ((poly:(real)list->real->real)
              ((poly_cmul:real->(real)list->(real)list) (h:real)
              ((poly_diff:(real)list->(real)list) (p2:(real)list)))
             (x:real))
            ((real_add:real->real->real) ((real_of_num:num->real)0)
            ((real_mul:real->real->real) (x:real)
            ((real_mul:real->real->real)
             ((poly:(real)list->real->real) (t:(real)list) (x:real))
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p2:(real)list))
            (x:real))))))
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_add:real->real->real) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (t:(real)list))
              (x:real))))
             ((poly:(real)list->real->real) (t:(real)list) (x:real)))
            ((poly:(real)list->real->real) (p2:(real)list) (x:real))) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [POLY_DIFF_CMUL; POLY_ADD; POLY_MUL]),5,12,13;
        !(x:real).
            (real_add:real->real->real)
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list)
             ((poly_cmul:real->(real)list->(real)list) (h:real)
             (p2:(real)list)))
            (x:real))
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list)
             ((CONS:real->(real)list->(real)list)
              ((real_of_num:num->real)0)
             ((poly_mul:(real)list->(real)list->(real)list)
              (t:(real)list)
             (p2:(real)list))))
            (x:real)) =
            (real_add:real->real->real)
            ((real_add:real->real->real)
             ((poly:(real)list->real->real)
              ((poly_cmul:real->(real)list->(real)list) (h:real)
              ((poly_diff:(real)list->(real)list) (p2:(real)list)))
             (x:real))
            ((poly:(real)list->real->real)
             ((CONS:real->(real)list->(real)list)
              ((real_of_num:num->real)0)
             ((poly_mul:(real)list->(real)list->(real)list)
              (t:(real)list)
             ((poly_diff:(real)list->(real)list) (p2:(real)list))))
            (x:real)))
            ((poly:(real)list->real->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              ((poly_diff:(real)list->(real)list)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list)))
             (p2:(real)list))
            (x:real)) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [poly; POLY_ADD; POLY_DIFF_MUL_LEMMA; POLY_MUL]),5,12,14;
        (poly:(real)list->real->real)
        ((poly_diff:(real)list->(real)list)
        ((poly_add:(real)list->(real)list->(real)list)
         ((poly_cmul:real->(real)list->(real)list) (h:real)
         (p2:(real)list))
        ((CONS:real->(real)list->(real)list) ((real_of_num:num->real)0)
        ((poly_mul:(real)list->(real)list->(real)list) (t:(real)list)
        (p2:(real)list))))) =
        (poly:(real)list->real->real)
        ((poly_add:(real)list->(real)list->(real)list)
         ((poly_add:(real)list->(real)list->(real)list)
          ((poly_cmul:real->(real)list->(real)list) (h:real)
          ((poly_diff:(real)list->(real)list) (p2:(real)list)))
         ((CONS:real->(real)list->(real)list)
          ((real_of_num:num->real)0)
         ((poly_mul:(real)list->(real)list->(real)list) (t:(real)list)
         ((poly_diff:(real)list->(real)list) (p2:(real)list)))))
        ((poly_mul:(real)list->(real)list->(real)list)
         ((poly_diff:(real)list->(real)list)
         ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
        (p2:(real)list))) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_DIFF_ADD; POLY_ADD]),5,12,15;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,12,16;
    qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),5,7,11;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly_mul]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
|miz}));;

let POLY_DIFF_EXP = Miz3_inline.prove
 (`!p n. poly (diff (p exp (SUC n))) =
         poly ((&(SUC n) ## (p exp n)) ** diff p)`,
  ("@binding:Library/poly.ml:371:4:POLY_DIFF_EXP:0", {miz|!(p:(real)list) (n:num).
    (poly:(real)list->real->real)
    ((poly_diff:(real)list->(real)list)
    ((poly_exp:(real)list->num->(real)list) (p:(real)list)
    ((SUC:num->num) (n:num)))) =
    (poly:(real)list->real->real)
    ((poly_mul:(real)list->(real)list->(real)list)
     ((poly_cmul:real->(real)list->(real)list)
      ((real_of_num:num->real)((SUC:num->num) (n:num)))
     ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num)))
    ((poly_diff:(real)list->(real)list) (p:(real)list))) [1]
proof
  let p be (real)list;
  !(x:real).
      (real_add:real->real->real)
      ((real_mul:real->real->real)
       ((poly:(real)list->real->real) (p:(real)list) (x:real))
      ((real_of_num:num->real)0))
      ((real_mul:real->real->real)
       ((poly:(real)list->real->real)
        ((poly_diff:(real)list->(real)list) (p:(real)list))
       (x:real))
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)0)))) =
      (real_mul:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)0))))
      ((poly:(real)list->real->real)
       ((poly_diff:(real)list->(real)list) (p:(real)list))
      (x:real)) [2] by REAL_ARITH_TAC;
  !(x:real).
      (real_add:real->real->real)
      ((real_mul:real->real->real)
       ((poly:(real)list->real->real) (p:(real)list) (x:real))
      ((poly:(real)list->real->real)
       ((poly_diff:(real)list->(real)list) [(real_of_num:num->real)1])
      (x:real)))
      ((real_mul:real->real->real)
       ((poly:(real)list->real->real)
        ((poly_diff:(real)list->(real)list) (p:(real)list))
       (x:real))
      ((poly:(real)list->real->real) [(real_of_num:num->real)1]
      (x:real))) =
      (real_mul:real->real->real)
      ((real_mul:real->real->real)
       ((real_of_num:num->real)((SUC:num->num) 0))
      ((poly:(real)list->real->real) [(real_of_num:num->real)1]
      (x:real)))
      ((poly:(real)list->real->real)
       ((poly_diff:(real)list->(real)list) (p:(real)list))
      (x:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly; POLY_DIFF_CLAUSES; ADD1; ADD_CLAUSES]),2;
  (poly:(real)list->real->real)
  ((poly_add:(real)list->(real)list->(real)list)
   ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
   ((poly_diff:(real)list->(real)list) [(real_of_num:num->real)1]))
  ((poly_mul:(real)list->(real)list->(real)list)
   ((poly_diff:(real)list->(real)list) (p:(real)list))
  [(real_of_num:num->real)1])) =
  (poly:(real)list->real->real)
  ((poly_mul:(real)list->(real)list->(real)list)
   ((poly_cmul:real->(real)list->(real)list)
    ((real_of_num:num->real)((SUC:num->num) 0))
   [(real_of_num:num->real)1])
  ((poly_diff:(real)list->(real)list) (p:(real)list))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; POLY_ADD; POLY_CMUL]),3;
  (poly:(real)list->real->real)
  ((poly_diff:(real)list->(real)list)
  ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
  ((poly_exp:(real)list->num->(real)list) (p:(real)list) 0))) =
  (poly:(real)list->real->real)
  ((poly_mul:(real)list->(real)list->(real)list)
   ((poly_cmul:real->(real)list->(real)list)
    ((real_of_num:num->real)((SUC:num->num) 0))
   [(real_of_num:num->real)1])
  ((poly_diff:(real)list->(real)list) (p:(real)list))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly_exp; POLY_DIFF_MUL]),4;
  (poly:(real)list->real->real)
  ((poly_diff:(real)list->(real)list)
  ((poly_exp:(real)list->num->(real)list) (p:(real)list)
  ((SUC:num->num) 0))) =
  (poly:(real)list->real->real)
  ((poly_mul:(real)list->(real)list->(real)list)
   ((poly_cmul:real->(real)list->(real)list)
    ((real_of_num:num->real)((SUC:num->num) 0))
   ((poly_exp:(real)list->num->(real)list) (p:(real)list) 0))
  ((poly_diff:(real)list->(real)list) (p:(real)list))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [poly_exp]),5;
  !(n:num).
      (poly:(real)list->real->real)
      ((poly_diff:(real)list->(real)list)
      ((poly_exp:(real)list->num->(real)list) (p:(real)list)
      ((SUC:num->num) (n:num)))) =
      (poly:(real)list->real->real)
      ((poly_mul:(real)list->(real)list->(real)list)
       ((poly_cmul:real->(real)list->(real)list)
        ((real_of_num:num->real)((SUC:num->num) (n:num)))
       ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num)))
      ((poly_diff:(real)list->(real)list) (p:(real)list)))
      ==> (poly:(real)list->real->real)
          ((poly_diff:(real)list->(real)list)
          ((poly_exp:(real)list->num->(real)list) (p:(real)list)
          ((SUC:num->num) ((SUC:num->num) (n:num))))) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list)
           ((poly_cmul:real->(real)list->(real)list)
            ((real_of_num:num->real)((SUC:num->num)
                                    ((SUC:num->num) (n:num))))
           ((poly_exp:(real)list->num->(real)list) (p:(real)list)
           ((SUC:num->num) (n:num))))
          ((poly_diff:(real)list->(real)list) (p:(real)list))) [7]
  proof
    let n be num;
    assume (poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list)
           ((poly_exp:(real)list->num->(real)list) (p:(real)list)
           ((SUC:num->num) (n:num)))) =
           (poly:(real)list->real->real)
           ((poly_mul:(real)list->(real)list->(real)list)
            ((poly_cmul:real->(real)list->(real)list)
             ((real_of_num:num->real)((SUC:num->num) (n:num)))
            ((poly_exp:(real)list->num->(real)list) (p:(real)list)
            (n:num)))
           ((poly_diff:(real)list->(real)list) (p:(real)list))) [8];
    !(x:real).
        (real_add:real->real->real)
        ((real_mul:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)1))
         ((poly:(real)list->real->real)
          ((poly_exp:(real)list->num->(real)list) (p:(real)list)
          (n:num))
         (x:real)))
        ((poly:(real)list->real->real)
         ((poly_diff:(real)list->(real)list) (p:(real)list))
        (x:real))))
        ((real_mul:real->real->real)
         ((poly:(real)list->real->real)
          ((poly_diff:(real)list->(real)list) (p:(real)list))
         (x:real))
        ((real_mul:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((poly:(real)list->real->real)
         ((poly_exp:(real)list->num->(real)list) (p:(real)list)
         (n:num))
        (x:real)))) =
        (real_mul:real->real->real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)1))
         ((real_of_num:num->real)1))
        ((real_mul:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((poly:(real)list->real->real)
         ((poly_exp:(real)list->num->(real)list) (p:(real)list)
         (n:num))
        (x:real))))
        ((poly:(real)list->real->real)
         ((poly_diff:(real)list->(real)list) (p:(real)list))
        (x:real)) [9] by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),8;
    !(x:real).
        (real_add:real->real->real)
        ((real_mul:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_of_num:num->real)((SUC:num->num) (n:num)))
         ((poly:(real)list->real->real)
          ((poly_exp:(real)list->num->(real)list) (p:(real)list)
          (n:num))
         (x:real)))
        ((poly:(real)list->real->real)
         ((poly_diff:(real)list->(real)list) (p:(real)list))
        (x:real))))
        ((real_mul:real->real->real)
         ((poly:(real)list->real->real)
          ((poly_diff:(real)list->(real)list) (p:(real)list))
         (x:real))
        ((real_mul:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((poly:(real)list->real->real)
         ((poly_exp:(real)list->num->(real)list) (p:(real)list)
         (n:num))
        (x:real)))) =
        (real_mul:real->real->real)
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((SUC:num->num)
                                 ((SUC:num->num) (n:num))))
        ((real_mul:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((poly:(real)list->real->real)
         ((poly_exp:(real)list->num->(real)list) (p:(real)list)
         (n:num))
        (x:real))))
        ((poly:(real)list->real->real)
         ((poly_diff:(real)list->(real)list) (p:(real)list))
        (x:real)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD1; GSYM REAL_OF_NUM_ADD]),8,9;
    !(x:real).
        (real_add:real->real->real)
        ((real_mul:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_of_num:num->real)((SUC:num->num) (n:num)))
         ((poly:(real)list->real->real)
          ((poly_exp:(real)list->num->(real)list) (p:(real)list)
          (n:num))
         (x:real)))
        ((poly:(real)list->real->real)
         ((poly_diff:(real)list->(real)list) (p:(real)list))
        (x:real))))
        ((real_mul:real->real->real)
         ((poly:(real)list->real->real)
          ((poly_diff:(real)list->(real)list) (p:(real)list))
         (x:real))
        ((poly:(real)list->real->real)
         ((poly_exp:(real)list->num->(real)list) (p:(real)list)
         ((SUC:num->num) (n:num)))
        (x:real))) =
        (real_mul:real->real->real)
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((SUC:num->num)
                                 ((SUC:num->num) (n:num))))
        ((real_mul:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((poly:(real)list->real->real)
         ((poly_exp:(real)list->num->(real)list) (p:(real)list)
         (n:num))
        (x:real))))
        ((poly:(real)list->real->real)
         ((poly_diff:(real)list->(real)list) (p:(real)list))
        (x:real)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly_exp; POLY_MUL]),8,10;
    (poly:(real)list->real->real)
    ((poly_add:(real)list->(real)list->(real)list)
     ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
     ((poly_diff:(real)list->(real)list)
     ((poly_exp:(real)list->num->(real)list) (p:(real)list)
     ((SUC:num->num) (n:num)))))
    ((poly_mul:(real)list->(real)list->(real)list)
     ((poly_diff:(real)list->(real)list) (p:(real)list))
    ((poly_exp:(real)list->num->(real)list) (p:(real)list)
    ((SUC:num->num) (n:num))))) =
    (poly:(real)list->real->real)
    ((poly_mul:(real)list->(real)list->(real)list)
     ((poly_cmul:real->(real)list->(real)list)
      ((real_of_num:num->real)((SUC:num->num) ((SUC:num->num) (n:num))))
     ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
     ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num))))
    ((poly_diff:(real)list->(real)list) (p:(real)list))) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [POLY_MUL; POLY_ADD; FUN_EQ_THM; POLY_CMUL]),8,11;
    (poly:(real)list->real->real)
    ((poly_diff:(real)list->(real)list)
    ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
    ((poly_exp:(real)list->num->(real)list) (p:(real)list)
    ((SUC:num->num) (n:num))))) =
    (poly:(real)list->real->real)
    ((poly_mul:(real)list->(real)list->(real)list)
     ((poly_cmul:real->(real)list->(real)list)
      ((real_of_num:num->real)((SUC:num->num) ((SUC:num->num) (n:num))))
     ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
     ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num))))
    ((poly_diff:(real)list->(real)list) (p:(real)list))) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [POLY_DIFF_MUL]),8,12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [poly_exp]),8,13;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),6,7;
|miz}));;

let POLY_DIFF_EXP_PRIME = Miz3_inline.prove
 (`!n a. poly (diff ([--a; &1] exp (SUC n))) =
         poly (&(SUC n) ## ([--a; &1] exp n))`,
  ("@binding:Library/poly.ml:385:4:POLY_DIFF_EXP_PRIME:0", {miz|!(n:num) (a:real).
    (poly:(real)list->real->real)
    ((poly_diff:(real)list->(real)list)
    ((poly_exp:(real)list->num->(real)list)
     [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
    ((SUC:num->num) (n:num)))) =
    (poly:(real)list->real->real)
    ((poly_cmul:real->(real)list->(real)list)
     ((real_of_num:num->real)((SUC:num->num) (n:num)))
    ((poly_exp:(real)list->num->(real)list)
     [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
    (n:num))) [1]
proof
  !(a:real) (n:num).
      (poly:(real)list->real->real)
      ((poly_diff:(real)list->(real)list)
      ((poly_exp:(real)list->num->(real)list)
       [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
      ((SUC:num->num) (n:num)))) =
      (poly:(real)list->real->real)
      ((poly_cmul:real->(real)list->(real)list)
       ((real_of_num:num->real)((SUC:num->num) (n:num)))
      ((poly_exp:(real)list->num->(real)list)
       [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
      (n:num))) [2]
  proof
    let a be real;
    let n be num;
    !(x:real).
    (real_mul:real->real->real)
    ((poly:(real)list->real->real)
     ((poly_cmul:real->(real)list->(real)list)
      ((real_of_num:num->real)((SUC:num->num) (n:num)))
     ((poly_exp:(real)list->num->(real)list)
      [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
     (n:num)))
    (x:real))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)1))
    ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)0))) =
    (poly:(real)list->real->real)
    ((poly_cmul:real->(real)list->(real)list)
     ((real_of_num:num->real)((SUC:num->num) (n:num)))
    ((poly_exp:(real)list->num->(real)list)
     [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
    (n:num)))
    (x:real) [3] by REAL_ARITH_TAC;
    !(x:real).
        (real_mul:real->real->real)
        ((poly:(real)list->real->real)
         ((poly_cmul:real->(real)list->(real)list)
          ((real_of_num:num->real)((SUC:num->num) (n:num)))
         ((poly_exp:(real)list->num->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         (n:num)))
        (x:real))
        ((poly:(real)list->real->real)
         [(real_mul:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)1)]
        (x:real)) =
        (poly:(real)list->real->real)
        ((poly_cmul:real->(real)list->(real)list)
         ((real_of_num:num->real)((SUC:num->num) (n:num)))
        ((poly_exp:(real)list->num->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        (n:num)))
        (x:real) [4] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly]),3;
    !(x:real).
        (real_mul:real->real->real)
        ((poly:(real)list->real->real)
         ((poly_cmul:real->(real)list->(real)list)
          ((real_of_num:num->real)((SUC:num->num) (n:num)))
         ((poly_exp:(real)list->num->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         (n:num)))
        (x:real))
        ((poly:(real)list->real->real)
         ((poly_diff:(real)list->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1])
        (x:real)) =
        (poly:(real)list->real->real)
        ((poly_cmul:real->(real)list->(real)list)
         ((real_of_num:num->real)((SUC:num->num) (n:num)))
        ((poly_exp:(real)list->num->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        (n:num)))
        (x:real) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly_diff; poly_diff_aux; TL; NOT_CONS_NIL]),4;
    (poly:(real)list->real->real)
    ((poly_mul:(real)list->(real)list->(real)list)
     ((poly_cmul:real->(real)list->(real)list)
      ((real_of_num:num->real)((SUC:num->num) (n:num)))
     ((poly_exp:(real)list->num->(real)list)
      [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
     (n:num)))
    ((poly_diff:(real)list->(real)list)
    [(real_neg:real->real) (a:real); (real_of_num:num->real)1])) =
    (poly:(real)list->real->real)
    ((poly_cmul:real->(real)list->(real)list)
     ((real_of_num:num->real)((SUC:num->num) (n:num)))
    ((poly_exp:(real)list->num->(real)list)
     [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
    (n:num))) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_MUL]),5;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [POLY_DIFF_EXP]),6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Key property that f(a) = 0 ==> (x - a) divides p(x). Very delicate!       *)
(* ------------------------------------------------------------------------- *)

let POLY_LINEAR_REM = Miz3_inline.prove
 (`!t h. ?q r. CONS h t = [r] ++ [--a; &1] ** q`,
  ("@binding:Library/poly.ml:397:4:POLY_LINEAR_REM:0", {miz|parameter a be real;
!(t:(real)list) (h:real).
    ?(q:(real)list) (r:real).
        (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
        (poly_add:(real)list->(real)list->(real)list) [(r:real)]
        ((poly_mul:(real)list->(real)list->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        (q:(real)list)) [1]
proof
  !(h:real).
      ?(q:(real)list) (r:real).
          [(h:real)] =
          (poly_add:(real)list->(real)list->(real)list) [(r:real)]
          ((poly_mul:(real)list->(real)list->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (q:(real)list)) [2]
  proof
    let h be real;
    [(h:real)] =
    (CONS:real->(real)list->(real)list)
    ((real_add:real->real->real) (h:real)
    ((HD:(real)list->real) [(real_of_num:num->real)0]))
    ((TL:(real)list->(real)list) [(real_of_num:num->real)0]) [3]
      by REWRITE_TAC [HD; TL; REAL_ADD_RID];
    [(h:real)] =
    (poly_add:(real)list->(real)list->(real)list) [(h:real)]
    ((poly_mul:(real)list->(real)list->(real)list)
     [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
    []) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly_add; poly_mul; poly_cmul; NOT_CONS_NIL]),3;
    ?(r:real).
        [(h:real)] =
        (poly_add:(real)list->(real)list->(real)list) [(r:real)]
        ((poly_mul:(real)list->(real)list->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        []) [5]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "h:real")),4;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "[]:real list")),5;
  !(h:real) (t:(real)list).
      (!(h:real).
           ?(q:(real)list) (r:real).
               (CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list) =
               (poly_add:(real)list->(real)list->(real)list) [(r:real)]
               ((poly_mul:(real)list->(real)list->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               (q:(real)list)))
      ==> (!(h':real).
               ?(q:(real)list) (r:real).
                   (CONS:real->(real)list->(real)list) (h':real)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)) =
                   (poly_add:(real)list->(real)list->(real)list)
                   [(r:real)]
                   ((poly_mul:(real)list->(real)list->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   (q:(real)list))) [6]
  proof
    let h be real;
    let t be (real)list;
    assume !(h:real).
               ?(q:(real)list) (r:real).
                   (CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list) =
                   (poly_add:(real)list->(real)list->(real)list)
                   [(r:real)]
                   ((poly_mul:(real)list->(real)list->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   (q:(real)list)) [7];
    !(k:real).
        ?(q:(real)list) (r:real).
            (CONS:real->(real)list->(real)list) (k:real)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)) =
            (poly_add:(real)list->(real)list->(real)list) [(r:real)]
            ((poly_mul:(real)list->(real)list->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (q:(real)list)) [8]
    proof
      let k be real;
      !(r:real) (q:(real)list).
          (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
          (poly_add:(real)list->(real)list->(real)list) [(r:real)]
          ((poly_mul:(real)list->(real)list->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (q:(real)list))
          ==> (?(q:(real)list) (r:real).
                   (CONS:real->(real)list->(real)list) (k:real)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)) =
                   (poly_add:(real)list->(real)list->(real)list)
                   [(r:real)]
                   ((poly_mul:(real)list->(real)list->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   (q:(real)list))) [9]
      proof
        let r be real;
        let q be (real)list;
        assume (CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list) =
               (poly_add:(real)list->(real)list->(real)list) [(r:real)]
               ((poly_mul:(real)list->(real)list->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               (q:(real)list)) [10];
        (k:real) =
        (real_add:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (r:real) (a:real))
        (k:real))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_neg:real->real) (a:real))
         (r:real))
        ((real_of_num:num->real)0)) [11]
          by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),10;
        [(real_add:real->real->real) (r:real)
         ((real_of_num:num->real)0)] =
        [(real_mul:real->real->real) ((real_of_num:num->real)1)
         (r:real)] [12]
          by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [REAL_ADD_RID; REAL_MUL_LID]),10;
        (poly_add:(real)list->(real)list->(real)list) [(r:real)]
        ((poly_add:(real)list->(real)list->(real)list)
         ((poly_cmul:real->(real)list->(real)list)
          ((real_neg:real->real) (a:real))
         [])
        ((CONS:real->(real)list->(real)list) ((real_of_num:num->real)0)
        ((poly_cmul:real->(real)list->(real)list)
         ((real_of_num:num->real)1)
        []))) =
        (poly_add:(real)list->(real)list->(real)list)
        ((poly_cmul:real->(real)list->(real)list)
         ((real_neg:real->real) (a:real))
        [])
        ((CONS:real->(real)list->(real)list)
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         (r:real))
        ((poly_cmul:real->(real)list->(real)list)
         ((real_of_num:num->real)1)
        [])) [13]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [POLY_ADD_CLAUSES; POLY_MUL_CLAUSES; poly_cmul]),10,12;
        !(h':real) (t':(real)list).
            (poly_add:(real)list->(real)list->(real)list) [(r:real)]
            ((poly_add:(real)list->(real)list->(real)list)
             ((poly_cmul:real->(real)list->(real)list)
              ((real_neg:real->real) (a:real))
             (t':(real)list))
            ((CONS:real->(real)list->(real)list)
             ((real_of_num:num->real)0)
            ((poly_cmul:real->(real)list->(real)list)
             ((real_of_num:num->real)1)
            (t':(real)list)))) =
            (poly_add:(real)list->(real)list->(real)list)
            ((poly_cmul:real->(real)list->(real)list)
             ((real_neg:real->real) (a:real))
            (t':(real)list))
            ((CONS:real->(real)list->(real)list)
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             (r:real))
            ((poly_cmul:real->(real)list->(real)list)
             ((real_of_num:num->real)1)
            (t':(real)list)))
            ==> (poly_add:(real)list->(real)list->(real)list)
                [(r:real)]
                ((poly_add:(real)list->(real)list->(real)list)
                 ((poly_cmul:real->(real)list->(real)list)
                  ((real_neg:real->real) (a:real))
                 ((CONS:real->(real)list->(real)list) (h':real)
                 (t':(real)list)))
                ((CONS:real->(real)list->(real)list)
                 ((real_of_num:num->real)0)
                ((poly_cmul:real->(real)list->(real)list)
                 ((real_of_num:num->real)1)
                ((CONS:real->(real)list->(real)list) (h':real)
                (t':(real)list))))) =
                (poly_add:(real)list->(real)list->(real)list)
                ((poly_cmul:real->(real)list->(real)list)
                 ((real_neg:real->real) (a:real))
                ((CONS:real->(real)list->(real)list) (h':real)
                (t':(real)list)))
                ((CONS:real->(real)list->(real)list)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)1)
                 (r:real))
                ((poly_cmul:real->(real)list->(real)list)
                 ((real_of_num:num->real)1)
                ((CONS:real->(real)list->(real)list) (h':real)
                (t':(real)list)))) [14]
        proof
          let h' be real;
          let t' be (real)list;
          assume (poly_add:(real)list->(real)list->(real)list)
                 [(r:real)]
                 ((poly_add:(real)list->(real)list->(real)list)
                  ((poly_cmul:real->(real)list->(real)list)
                   ((real_neg:real->real) (a:real))
                  (t':(real)list))
                 ((CONS:real->(real)list->(real)list)
                  ((real_of_num:num->real)0)
                 ((poly_cmul:real->(real)list->(real)list)
                  ((real_of_num:num->real)1)
                 (t':(real)list)))) =
                 (poly_add:(real)list->(real)list->(real)list)
                 ((poly_cmul:real->(real)list->(real)list)
                  ((real_neg:real->real) (a:real))
                 (t':(real)list))
                 ((CONS:real->(real)list->(real)list)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)1)
                  (r:real))
                 ((poly_cmul:real->(real)list->(real)list)
                  ((real_of_num:num->real)1)
                 (t':(real)list))) [15];
          (CONS:real->(real)list->(real)list)
          ((real_add:real->real->real) (r:real)
          ((real_mul:real->real->real) ((real_neg:real->real) (a:real))
          (h':real)))
          ((poly_add:(real)list->(real)list->(real)list)
           ((poly_cmul:real->(real)list->(real)list)
            ((real_neg:real->real) (a:real))
           (t':(real)list))
          ((CONS:real->(real)list->(real)list) (h':real)
          ((poly_cmul:real->(real)list->(real)list)
           ((real_of_num:num->real)1)
          (t':(real)list)))) =
          (CONS:real->(real)list->(real)list)
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_neg:real->real) (a:real))
           (h':real))
          (r:real))
          ((poly_add:(real)list->(real)list->(real)list)
           ((poly_cmul:real->(real)list->(real)list)
            ((real_neg:real->real) (a:real))
           (t':(real)list))
          ((CONS:real->(real)list->(real)list) (h':real)
          ((poly_cmul:real->(real)list->(real)list)
           ((real_of_num:num->real)1)
          (t':(real)list)))) [16]
            by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_ADD_AC]),10,15;
          (CONS:real->(real)list->(real)list)
          ((real_add:real->real->real) (r:real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_neg:real->real) (a:real))
           (h':real))
          ((real_of_num:num->real)0)))
          ((poly_add:(real)list->(real)list->(real)list)
           ((poly_cmul:real->(real)list->(real)list)
            ((real_neg:real->real) (a:real))
           (t':(real)list))
          ((CONS:real->(real)list->(real)list)
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           (h':real))
          ((poly_cmul:real->(real)list->(real)list)
           ((real_of_num:num->real)1)
          (t':(real)list)))) =
          (CONS:real->(real)list->(real)list)
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_neg:real->real) (a:real))
           (h':real))
          ((real_mul:real->real->real) ((real_of_num:num->real)1)
          (r:real)))
          ((poly_add:(real)list->(real)list->(real)list)
           ((poly_cmul:real->(real)list->(real)list)
            ((real_neg:real->real) (a:real))
           (t':(real)list))
          ((CONS:real->(real)list->(real)list)
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           (h':real))
          ((poly_cmul:real->(real)list->(real)list)
           ((real_of_num:num->real)1)
          (t':(real)list)))) [17]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ADD_RID; REAL_MUL_LID]),10,15,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [POLY_ADD_CLAUSES; POLY_MUL_CLAUSES; poly_cmul]),10,15,17;
        !(q:(real)list).
            (poly_add:(real)list->(real)list->(real)list) [(r:real)]
            ((poly_add:(real)list->(real)list->(real)list)
             ((poly_cmul:real->(real)list->(real)list)
              ((real_neg:real->real) (a:real))
             (q:(real)list))
            ((CONS:real->(real)list->(real)list)
             ((real_of_num:num->real)0)
            ((poly_cmul:real->(real)list->(real)list)
             ((real_of_num:num->real)1)
            (q:(real)list)))) =
            (poly_add:(real)list->(real)list->(real)list)
            ((poly_cmul:real->(real)list->(real)list)
             ((real_neg:real->real) (a:real))
            (q:(real)list))
            ((CONS:real->(real)list->(real)list)
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             (r:real))
            ((poly_cmul:real->(real)list->(real)list)
             ((real_of_num:num->real)1)
            (q:(real)list))) [18]
          by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),10,13,14;
        (poly_add:(real)list->(real)list->(real)list) [(r:real)]
        ((poly_add:(real)list->(real)list->(real)list)
         ((poly_cmul:real->(real)list->(real)list)
          ((real_neg:real->real) (a:real))
         (q:(real)list))
        ((CONS:real->(real)list->(real)list) ((real_of_num:num->real)0)
        ((poly_cmul:real->(real)list->(real)list)
         ((real_of_num:num->real)1)
        (q:(real)list)))) =
        (poly_add:(real)list->(real)list->(real)list)
        ((poly_cmul:real->(real)list->(real)list)
         ((real_neg:real->real) (a:real))
        (q:(real)list))
        ((CONS:real->(real)list->(real)list)
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         (r:real))
        ((poly_cmul:real->(real)list->(real)list)
         ((real_of_num:num->real)1)
        (q:(real)list))) [19]
          by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "q:real list"), (parse_term "q:real list"))),10,18;
        (k:real) =
        (real_add:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (r:real) (a:real))
        (k:real))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_neg:real->real) (a:real))
         (r:real))
        ((real_of_num:num->real)0)) /\
        (poly_add:(real)list->(real)list->(real)list) [(r:real)]
        ((poly_add:(real)list->(real)list->(real)list)
         ((poly_cmul:real->(real)list->(real)list)
          ((real_neg:real->real) (a:real))
         (q:(real)list))
        ((CONS:real->(real)list->(real)list) ((real_of_num:num->real)0)
        ((poly_cmul:real->(real)list->(real)list)
         ((real_of_num:num->real)1)
        (q:(real)list)))) =
        (poly_add:(real)list->(real)list->(real)list)
        ((poly_cmul:real->(real)list->(real)list)
         ((real_neg:real->real) (a:real))
        (q:(real)list))
        ((CONS:real->(real)list->(real)list)
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         (r:real))
        ((poly_cmul:real->(real)list->(real)list)
         ((real_of_num:num->real)1)
        (q:(real)list))) [20]
          by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),10,11,19;
        (CONS:real->(real)list->(real)list) (k:real)
        ((poly_add:(real)list->(real)list->(real)list) [(r:real)]
        ((poly_add:(real)list->(real)list->(real)list)
         ((poly_cmul:real->(real)list->(real)list)
          ((real_neg:real->real) (a:real))
         (q:(real)list))
        ((CONS:real->(real)list->(real)list) ((real_of_num:num->real)0)
        ((poly_cmul:real->(real)list->(real)list)
         ((real_of_num:num->real)1)
        (q:(real)list))))) =
        (CONS:real->(real)list->(real)list)
        ((real_add:real->real->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) (r:real) (a:real))
         (k:real))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_neg:real->real) (a:real))
         (r:real))
        ((real_of_num:num->real)0)))
        ((poly_add:(real)list->(real)list->(real)list)
         ((poly_cmul:real->(real)list->(real)list)
          ((real_neg:real->real) (a:real))
         (q:(real)list))
        ((CONS:real->(real)list->(real)list)
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         (r:real))
        ((poly_cmul:real->(real)list->(real)list)
         ((real_of_num:num->real)1)
        (q:(real)list)))) [21]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONS_11]),10,20;
        (CONS:real->(real)list->(real)list) (k:real)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
        (poly_add:(real)list->(real)list->(real)list)
        [(real_add:real->real->real)
         ((real_mul:real->real->real) (r:real) (a:real))
         (k:real)]
        ((poly_mul:(real)list->(real)list->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        ((CONS:real->(real)list->(real)list) (r:real) (q:(real)list))) [22]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [POLY_ADD_CLAUSES; POLY_MUL_CLAUSES; poly_cmul]),10,21;
        ?(r':real).
            (CONS:real->(real)list->(real)list) (k:real)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)) =
            (poly_add:(real)list->(real)list->(real)list) [(r':real)]
            ((poly_mul:(real)list->(real)list->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            ((CONS:real->(real)list->(real)list) (r:real)
            (q:(real)list))) [23]
          by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "r * a + k")),10,22;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "CONS (r:real) q")),10,23;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) STRIP_ASSUME_TAC (SPEC (parse_term "h:real")))),7,9;
    !(h':real).
        ?(q:(real)list) (r:real).
            (CONS:real->(real)list->(real)list) (h':real)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)) =
            (poly_add:(real)list->(real)list->(real)list) [(r:real)]
            ((poly_mul:(real)list->(real)list->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (q:(real)list)) [24]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "k:real")),7,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),7,24;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,6;
|miz}));;

let POLY_LINEAR_DIVIDES = Miz3_inline.prove
 (`!a p. (poly p a = &0) <=> (p = []) \/ ?q. p = [--a; &1] ** q`,
  ("@binding:Library/poly.ml:415:4:POLY_LINEAR_DIVIDES:0", {miz|!(a:real) (p:(real)list).
    ((poly:(real)list->real->real) (p:(real)list) (a:real) =
     (real_of_num:num->real)0) =
    ((p:(real)list) = [] \/
     (?(q:(real)list).
          (p:(real)list) =
          (poly_mul:(real)list->(real)list->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (q:(real)list))) [1]
proof
  let a be real;
  ((((=) :bool->bool->bool)
    ((((=) :real->real->bool)
      (((poly :(real)list->real->real) (NIL :(real)list)) (a :real)))
     ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
   ((((\/) :bool->bool->bool)
     ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
      (NIL :(real)list)))
    (((?) :((real)list->bool)->bool)
     (\(q :(real)list).
      ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
       (((poly_mul :(real)list->(real)list->(real)list)
         (((CONS :real->(real)list->(real)list)
           ((real_neg :real->real) (a :real)))
          (((CONS :real->(real)list->(real)list)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           (NIL :(real)list)))) (q :(real)list))))))) [2]
    by REWRITE_TAC [poly];
  !(h:real) (t:(real)list).
      ((poly:(real)list->real->real) (t:(real)list) (a:real) =
       (real_of_num:num->real)0) =
      ((t:(real)list) = [] \/
       (?(q:(real)list).
            (t:(real)list) =
            (poly_mul:(real)list->(real)list->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (q:(real)list)))
      ==> ((poly:(real)list->real->real)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list))
           (a:real) =
           (real_of_num:num->real)0) =
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
           [] \/
           (?(q:(real)list).
                (CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list) =
                (poly_mul:(real)list->(real)list->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
                (q:(real)list))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume ((poly:(real)list->real->real) (t:(real)list) (a:real) =
            (real_of_num:num->real)0) =
           ((t:(real)list) = [] \/
            (?(q:(real)list).
                 (t:(real)list) =
                 (poly_mul:(real)list->(real)list->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                 (q:(real)list))) [4];
    (poly:(real)list->real->real)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
    (a:real) =
    (real_of_num:num->real)0
    ==> (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
        [] \/
        (?(q:(real)list).
             (CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list) =
             (poly_mul:(real)list->(real)list->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (q:(real)list)) [5]
    proof
      assume (poly:(real)list->real->real)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))
             (a:real) =
             (real_of_num:num->real)0 [6];
      !(r:real) (q:(real)list).
          (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
          (poly_add:(real)list->(real)list->(real)list) [(r:real)]
          ((poly_mul:(real)list->(real)list->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (q:(real)list))
          ==> (?(q:(real)list).
                   (CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list) =
                   (poly_mul:(real)list->(real)list->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                   (q:(real)list)) [7]
      proof
        let r be real;
        let q be (real)list;
        assume (CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list) =
               (poly_add:(real)list->(real)list->(real)list) [(r:real)]
               ((poly_mul:(real)list->(real)list->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               (q:(real)list)) [8];
        (real_add:real->real->real) (r:real)
        ((real_mul:real->real->real) ((real_of_num:num->real)0)
        ((poly:(real)list->real->real) (q:(real)list) (a:real))) =
        (real_of_num:num->real)0
        ==> (r:real) = (real_of_num:num->real)0 [9]
          by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,8;
        (real_add:real->real->real) (r:real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) ((real_neg:real->real) (a:real))
         (a:real))
        ((poly:(real)list->real->real) (q:(real)list) (a:real))) =
        (real_of_num:num->real)0
        ==> (r:real) = (real_of_num:num->real)0 [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "--a + a = &0")]),4,8,9;
        (real_add:real->real->real)
        ((poly:(real)list->real->real) [(r:real)] (a:real))
        ((real_mul:real->real->real)
         ((poly:(real)list->real->real)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         (a:real))
        ((poly:(real)list->real->real) (q:(real)list) (a:real))) =
        (real_of_num:num->real)0
        ==> (r:real) = (real_of_num:num->real)0 [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [poly; REAL_MUL_RZERO; REAL_ADD_RID; REAL_MUL_RID]),4,8,10;
        (poly:(real)list->real->real)
        ((poly_add:(real)list->(real)list->(real)list) [(r:real)]
        ((poly_mul:(real)list->(real)list->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        (q:(real)list)))
        (a:real) =
        (real_of_num:num->real)0
        ==> (r:real) = (real_of_num:num->real)0 [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [POLY_ADD; POLY_MUL]),4,8,11;
        (poly:(real)list->real->real)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        (a:real) =
        (real_of_num:num->real)0
        ==> (r:real) = (real_of_num:num->real)0 [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,8,12;
        (r:real) = (real_of_num:num->real)0 [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "poly (CONS h t) a = &0")),4,6,8,13;
        (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
        (poly_add:(real)list->(real)list->(real)list)
        [(real_of_num:num->real)0]
        ((poly_mul:(real)list->(real)list->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        (q:(real)list))
        ==> (poly_add:(real)list->(real)list->(real)list)
            [(real_of_num:num->real)0]
            ((poly_mul:(real)list->(real)list->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (q:(real)list)) =
            (poly_mul:(real)list->(real)list->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (q:(real)list) [15]
        proof
          assume (CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list) =
                 (poly_add:(real)list->(real)list->(real)list)
                 [(real_of_num:num->real)0]
                 ((poly_mul:(real)list->(real)list->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (q:(real)list)) [16];
          (poly_add:(real)list->(real)list->(real)list)
          [(real_of_num:num->real)0]
          ((poly_add:(real)list->(real)list->(real)list)
           ((poly_cmul:real->(real)list->(real)list)
            ((real_neg:real->real) (a:real))
           [])
          ((CONS:real->(real)list->(real)list)
           ((real_of_num:num->real)0)
          ((poly_cmul:real->(real)list->(real)list)
           ((real_of_num:num->real)1)
          []))) =
          (poly_add:(real)list->(real)list->(real)list)
          ((poly_cmul:real->(real)list->(real)list)
           ((real_neg:real->real) (a:real))
          [])
          ((CONS:real->(real)list->(real)list)
           ((real_of_num:num->real)0)
          ((poly_cmul:real->(real)list->(real)list)
           ((real_of_num:num->real)1)
          [])) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [poly_cmul; poly_add; NOT_CONS_NIL; HD; TL; REAL_ADD_LID]),4,6,16;
          !(h':real) (t':(real)list).
              (poly_add:(real)list->(real)list->(real)list)
              [(real_of_num:num->real)0]
              ((poly_add:(real)list->(real)list->(real)list)
               ((poly_cmul:real->(real)list->(real)list)
                ((real_neg:real->real) (a:real))
               (t':(real)list))
              ((CONS:real->(real)list->(real)list)
               ((real_of_num:num->real)0)
              ((poly_cmul:real->(real)list->(real)list)
               ((real_of_num:num->real)1)
              (t':(real)list)))) =
              (poly_add:(real)list->(real)list->(real)list)
              ((poly_cmul:real->(real)list->(real)list)
               ((real_neg:real->real) (a:real))
              (t':(real)list))
              ((CONS:real->(real)list->(real)list)
               ((real_of_num:num->real)0)
              ((poly_cmul:real->(real)list->(real)list)
               ((real_of_num:num->real)1)
              (t':(real)list)))
              ==> (poly_add:(real)list->(real)list->(real)list)
                  [(real_of_num:num->real)0]
                  ((poly_add:(real)list->(real)list->(real)list)
                   ((poly_cmul:real->(real)list->(real)list)
                    ((real_neg:real->real) (a:real))
                   ((CONS:real->(real)list->(real)list) (h':real)
                   (t':(real)list)))
                  ((CONS:real->(real)list->(real)list)
                   ((real_of_num:num->real)0)
                  ((poly_cmul:real->(real)list->(real)list)
                   ((real_of_num:num->real)1)
                  ((CONS:real->(real)list->(real)list) (h':real)
                  (t':(real)list))))) =
                  (poly_add:(real)list->(real)list->(real)list)
                  ((poly_cmul:real->(real)list->(real)list)
                   ((real_neg:real->real) (a:real))
                  ((CONS:real->(real)list->(real)list) (h':real)
                  (t':(real)list)))
                  ((CONS:real->(real)list->(real)list)
                   ((real_of_num:num->real)0)
                  ((poly_cmul:real->(real)list->(real)list)
                   ((real_of_num:num->real)1)
                  ((CONS:real->(real)list->(real)list) (h':real)
                  (t':(real)list)))) [18]
          proof
            let h' be real;
            let t' be (real)list;
            assume (poly_add:(real)list->(real)list->(real)list)
                   [(real_of_num:num->real)0]
                   ((poly_add:(real)list->(real)list->(real)list)
                    ((poly_cmul:real->(real)list->(real)list)
                     ((real_neg:real->real) (a:real))
                    (t':(real)list))
                   ((CONS:real->(real)list->(real)list)
                    ((real_of_num:num->real)0)
                   ((poly_cmul:real->(real)list->(real)list)
                    ((real_of_num:num->real)1)
                   (t':(real)list)))) =
                   (poly_add:(real)list->(real)list->(real)list)
                   ((poly_cmul:real->(real)list->(real)list)
                    ((real_neg:real->real) (a:real))
                   (t':(real)list))
                   ((CONS:real->(real)list->(real)list)
                    ((real_of_num:num->real)0)
                   ((poly_cmul:real->(real)list->(real)list)
                    ((real_of_num:num->real)1)
                   (t':(real)list))) [19];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [poly_cmul; poly_add; NOT_CONS_NIL; HD; TL; REAL_ADD_LID]),4,6,16,19;
          !(q:(real)list).
              (poly_add:(real)list->(real)list->(real)list)
              [(real_of_num:num->real)0]
              ((poly_add:(real)list->(real)list->(real)list)
               ((poly_cmul:real->(real)list->(real)list)
                ((real_neg:real->real) (a:real))
               (q:(real)list))
              ((CONS:real->(real)list->(real)list)
               ((real_of_num:num->real)0)
              ((poly_cmul:real->(real)list->(real)list)
               ((real_of_num:num->real)1)
              (q:(real)list)))) =
              (poly_add:(real)list->(real)list->(real)list)
              ((poly_cmul:real->(real)list->(real)list)
               ((real_neg:real->real) (a:real))
              (q:(real)list))
              ((CONS:real->(real)list->(real)list)
               ((real_of_num:num->real)0)
              ((poly_cmul:real->(real)list->(real)list)
               ((real_of_num:num->real)1)
              (q:(real)list))) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),4,6,16,17,18;
          (poly_add:(real)list->(real)list->(real)list)
          [(real_of_num:num->real)0]
          ((poly_add:(real)list->(real)list->(real)list)
           ((poly_cmul:real->(real)list->(real)list)
            ((real_neg:real->real) (a:real))
           (q:(real)list))
          ((CONS:real->(real)list->(real)list)
           ((real_of_num:num->real)0)
          ((poly_cmul:real->(real)list->(real)list)
           ((real_of_num:num->real)1)
          (q:(real)list)))) =
          (poly_add:(real)list->(real)list->(real)list)
          ((poly_cmul:real->(real)list->(real)list)
           ((real_neg:real->real) (a:real))
          (q:(real)list))
          ((CONS:real->(real)list->(real)list)
           ((real_of_num:num->real)0)
          ((poly_cmul:real->(real)list->(real)list)
           ((real_of_num:num->real)1)
          (q:(real)list))) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "q:real list"), (parse_term "q:real list"))),4,6,16,20;
          (poly_add:(real)list->(real)list->(real)list)
          [(real_of_num:num->real)0]
          (if [(real_of_num:num->real)1] = []
           then (poly_cmul:real->(real)list->(real)list)
                ((real_neg:real->real) (a:real))
                (q:(real)list)
           else (poly_add:(real)list->(real)list->(real)list)
                ((poly_cmul:real->(real)list->(real)list)
                 ((real_neg:real->real) (a:real))
                (q:(real)list))
                ((CONS:real->(real)list->(real)list)
                 ((real_of_num:num->real)0)
                ((poly_cmul:real->(real)list->(real)list)
                 ((real_of_num:num->real)1)
                (q:(real)list)))) =
          (if [(real_of_num:num->real)1] = []
           then (poly_cmul:real->(real)list->(real)list)
                ((real_neg:real->real) (a:real))
                (q:(real)list)
           else (poly_add:(real)list->(real)list->(real)list)
                ((poly_cmul:real->(real)list->(real)list)
                 ((real_neg:real->real) (a:real))
                (q:(real)list))
                ((CONS:real->(real)list->(real)list)
                 ((real_of_num:num->real)0)
                ((poly_cmul:real->(real)list->(real)list)
                 ((real_of_num:num->real)1)
                (q:(real)list)))) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_CONS_NIL]),4,6,16,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [poly_mul]),4,6,16,22;
        (poly_add:(real)list->(real)list->(real)list) [(r:real)]
        ((poly_mul:(real)list->(real)list->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        (q:(real)list)) =
        (poly_mul:(real)list->(real)list->(real)list)
        [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        (q:(real)list) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "r = &0") SUBST_ALL_TAC),4,6,8,14,15;
        (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
        (poly_mul:(real)list->(real)list->(real)list)
        [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        (q:(real)list) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,8,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "q:real list")),4,6,8,24;
      ?(q:(real)list).
          (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
          (poly_mul:(real)list->(real)list->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (q:(real)list) [25]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_ASSUME_TAC (SPEC_ALL POLY_LINEAR_REM)),4,6,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ2_TAC),4,6,25;
    (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) = []
    ==> (poly:(real)list->real->real)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        (a:real) =
        (real_of_num:num->real)0 [26]
    proof
      assume (CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list) =
             [] [27];
      (poly:(real)list->real->real) [] (a:real) =
      (real_of_num:num->real)0 [28]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [poly]),4,27;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,27,28;
    !(q:(real)list).
        (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
        (poly_mul:(real)list->(real)list->(real)list)
        [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        (q:(real)list)
        ==> (poly:(real)list->real->real)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list))
            (a:real) =
            (real_of_num:num->real)0 [29]
    proof
      let q be (real)list;
      assume (CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list) =
             (poly_mul:(real)list->(real)list->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (q:(real)list) [30];
      (real_mul:real->real->real) ((real_of_num:num->real)0)
      ((poly:(real)list->real->real) (q:(real)list) (a:real)) =
      (real_of_num:num->real)0 [31]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,30;
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_neg:real->real) (a:real))
      (a:real))
      ((poly:(real)list->real->real) (q:(real)list) (a:real)) =
      (real_of_num:num->real)0 [32]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "--a + a = &0")]),4,30,31;
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_neg:real->real) (a:real))
      ((real_mul:real->real->real) (a:real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) (a:real) ((real_of_num:num->real)0)))))
      ((poly:(real)list->real->real) (q:(real)list) (a:real)) =
      (real_of_num:num->real)0 [33]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [poly; REAL_MUL_RZERO; REAL_ADD_RID; REAL_MUL_RID]),4,30,32;
      (real_mul:real->real->real)
      ((poly:(real)list->real->real)
       [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
      (a:real))
      ((poly:(real)list->real->real) (q:(real)list) (a:real)) =
      (real_of_num:num->real)0 [34]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [poly]),4,30,33;
      (poly:(real)list->real->real)
      ((poly_mul:(real)list->(real)list->(real)list)
       [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
      (q:(real)list))
      (a:real) =
      (real_of_num:num->real)0 [35]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [POLY_MUL]),4,30,34;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,30,35;
    (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) = [] \/
    (?(q:(real)list).
         (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
         (poly_mul:(real)list->(real)list->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         (q:(real)list))
    ==> (poly:(real)list->real->real)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        (a:real) =
        (real_of_num:num->real)0 [36]
      by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),4,26,29;
    ((poly:(real)list->real->real)
     ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
     (a:real) =
     (real_of_num:num->real)0) =
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) = [] \/
     (?(q:(real)list).
          (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
          (poly_mul:(real)list->(real)list->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (q:(real)list))) [37]
      by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),4,5,36;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),4,37;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Thanks to the finesse of the above, we can use length rather than degree. *)
(* ------------------------------------------------------------------------- *)

let POLY_LENGTH_MUL = Miz3_inline.prove
 (`!q. LENGTH([--a; &1] ** q) = SUC(LENGTH q)`,
  ("@binding:Library/poly.ml:441:4:POLY_LENGTH_MUL:0", {miz|parameter a be real;
!(q:(real)list).
    (LENGTH:(real)list->num)
    ((poly_mul:(real)list->(real)list->(real)list)
     [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
    (q:(real)list)) =
    (SUC:num->num) ((LENGTH:(real)list->num) (q:(real)list)) [1] by exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!p h k a. LENGTH (k ## p ++ CONS h (a ## p)) = SUC(LENGTH p)\"),\n      (then_ LIST_INDUCT_TAC\n         (ASM_REWRITE_TAC [poly_cmul; POLY_ADD_CLAUSES; LENGTH]))) in\nREWRITE_TAC [poly_mul; NOT_CONS_NIL; lemma]";
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Thus a nontrivial polynomial of degree n has no more than n roots.        *)
(* ------------------------------------------------------------------------- *)

let POLY_ROOTS_INDEX_LEMMA = Miz3_inline.prove
 (`!n. !p. ~(poly p = poly []) /\ (LENGTH p = n)
           ==> ?i. !x. (poly p (x) = &0) ==> ?m. m <= n /\ (x = i m)`,
  ("@binding:Library/poly.ml:453:4:POLY_ROOTS_INDEX_LEMMA:0", {miz|!(n:num) (p:(real)list).
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) []) /\
    (LENGTH:(real)list->num) (p:(real)list) = (n:num)
    ==> (?(i:num->real).
             !(x:real).
                 (poly:(real)list->real->real) (p:(real)list) (x:real) =
                 (real_of_num:num->real)0
                 ==> (?(m:num).
                          (m:num) <= (n:num) /\
                          (x:real) = (i:num->real) (m:num))) [1]
proof
  !(p:(real)list).
      ~((poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real) []) /\
      (p:(real)list) = []
      ==> (?(i:num->real).
               !(x:real).
                   (poly:(real)list->real->real) (p:(real)list)
                   (x:real) =
                   (real_of_num:num->real)0
                   ==> (?(m:num).
                            (m:num) <= 0 /\
                            (x:real) = (i:num->real) (m:num))) [2]
    by MESON_TAC [];
  !(p:(real)list).
      ~((poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real) []) /\
      (LENGTH:(real)list->num) (p:(real)list) = 0
      ==> (?(i:num->real).
               !(x:real).
                   (poly:(real)list->real->real) (p:(real)list)
                   (x:real) =
                   (real_of_num:num->real)0
                   ==> (?(m:num).
                            (m:num) <= 0 /\
                            (x:real) = (i:num->real) (m:num))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LENGTH_EQ_NIL]),2;
  !(n:num).
      (!(p:(real)list).
           ~((poly:(real)list->real->real) (p:(real)list) =
             (poly:(real)list->real->real) []) /\
           (LENGTH:(real)list->num) (p:(real)list) = (n:num)
           ==> (?(i:num->real).
                    !(x:real).
                        (poly:(real)list->real->real) (p:(real)list)
                        (x:real) =
                        (real_of_num:num->real)0
                        ==> (?(m:num).
                                 (m:num) <= (n:num) /\
                                 (x:real) = (i:num->real) (m:num))))
      ==> (!(p:(real)list).
               ~((poly:(real)list->real->real) (p:(real)list) =
                 (poly:(real)list->real->real) []) /\
               (LENGTH:(real)list->num) (p:(real)list) =
               (SUC:num->num) (n:num)
               ==> (?(i:num->real).
                        !(x:real).
                            (poly:(real)list->real->real)
                            (p:(real)list)
                            (x:real) =
                            (real_of_num:num->real)0
                            ==> (?(m:num).
                                     (m:num) <= (SUC:num->num) (n:num) /\
                                     (x:real) = (i:num->real) (m:num)))) [4]
  proof
    let n be num;
    assume !(p:(real)list).
               ~((poly:(real)list->real->real) (p:(real)list) =
                 (poly:(real)list->real->real) []) /\
               (LENGTH:(real)list->num) (p:(real)list) = (n:num)
               ==> (?(i:num->real).
                        !(x:real).
                            (poly:(real)list->real->real)
                            (p:(real)list)
                            (x:real) =
                            (real_of_num:num->real)0
                            ==> (?(m:num).
                                     (m:num) <= (n:num) /\
                                     (x:real) = (i:num->real) (m:num))) [5];
    !(p:(real)list).
        (LENGTH:(real)list->num) (p:(real)list) =
        (SUC:num->num) (n:num)
        ==> ~((poly:(real)list->real->real) (p:(real)list) =
              (poly:(real)list->real->real) [])
        ==> (?(i:num->real).
                 !(x:real).
                     (poly:(real)list->real->real) (p:(real)list)
                     (x:real) =
                     (real_of_num:num->real)0
                     ==> (?(m:num).
                              (m:num) <= (SUC:num->num) (n:num) /\
                              (x:real) = (i:num->real) (m:num))) [6]
    proof
      let p be (real)list;
      assume (LENGTH:(real)list->num) (p:(real)list) =
             (SUC:num->num) (n:num) [7];
      assume ~((poly:(real)list->real->real) (p:(real)list) =
               (poly:(real)list->real->real) []) [8];
      (?(a:real).
           (poly:(real)list->real->real) (p:(real)list) (a:real) =
           (real_of_num:num->real)0)
      ==> (?(i:num->real).
               !(x:real).
                   (poly:(real)list->real->real) (p:(real)list)
                   (x:real) =
                   (real_of_num:num->real)0
                   ==> (?(m:num).
                            (m:num) <= (SUC:num->num) (n:num) /\
                            (x:real) = (i:num->real) (m:num))) [9]
      proof
        assume ?(a:real).
                   (poly:(real)list->real->real) (p:(real)list)
                   (a:real) =
                   (real_of_num:num->real)0 [10];
        !(a:real).
            (poly:(real)list->real->real) (p:(real)list) (a:real) =
            (real_of_num:num->real)0
            ==> (?(i:num->real).
                     !(x:real).
                         (poly:(real)list->real->real) (p:(real)list)
                         (x:real) =
                         (real_of_num:num->real)0
                         ==> (?(m:num).
                                  (m:num) <= (SUC:num->num) (n:num) /\
                                  (x:real) = (i:num->real) (m:num))) [11]
        proof
          let a be real;
          (p:(real)list) = []
          ==> (?(i:num->real).
                   !(x:real).
                       (poly:(real)list->real->real) (p:(real)list)
                       (x:real) =
                       (real_of_num:num->real)0
                       ==> (?(m:num).
                                (m:num) <= (SUC:num->num) (n:num) /\
                                (x:real) = (i:num->real) (m:num))) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),5,8,7;
          !(q:(real)list).
              (LENGTH:(real)list->num)
              ((poly_mul:(real)list->(real)list->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              (q:(real)list)) =
              (SUC:num->num) (n:num)
              ==> ~((poly:(real)list->real->real)
                    ((poly_mul:(real)list->(real)list->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    (q:(real)list)) =
                    (poly:(real)list->real->real) [])
              ==> (?(i:num->real).
                       !(x:real).
                           (poly:(real)list->real->real)
                           ((poly_mul:(real)list->(real)list->(real)list)
                            [(real_neg:real->real) (a:real);
                             (real_of_num:num->real)1]
                           (q:(real)list))
                           (x:real) =
                           (real_of_num:num->real)0
                           ==> (?(m:num).
                                    (m:num) <= (SUC:num->num) (n:num) /\
                                    (x:real) = (i:num->real) (m:num))) [13]
          proof
            let q be (real)list;
            assume (LENGTH:(real)list->num)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   (q:(real)list)) =
                   (SUC:num->num) (n:num) [14];
            assume ~((poly:(real)list->real->real)
                     ((poly_mul:(real)list->(real)list->(real)list)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     (q:(real)list)) =
                     (poly:(real)list->real->real) []) [15];
            (LENGTH:(real)list->num) (q:(real)list) = (n:num)
            ==> ~((poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (q:(real)list)) =
                  (poly:(real)list->real->real) [])
            ==> (!(p:(real)list).
                     ~((poly:(real)list->real->real) (p:(real)list) =
                       (poly:(real)list->real->real) []) /\
                     (LENGTH:(real)list->num) (p:(real)list) = (n:num)
                     ==> (?(i:num->real).
                              !(x:real).
                                  (poly:(real)list->real->real)
                                  (p:(real)list)
                                  (x:real) =
                                  (real_of_num:num->real)0
                                  ==> (?(m:num).
                                           (m:num) <= (n:num) /\
                                           (x:real) =
                                           (i:num->real) (m:num))))
            ==> (?(i:num->real).
                     !(x:real).
                         (poly:(real)list->real->real)
                         ((poly_mul:(real)list->(real)list->(real)list)
                          [(real_neg:real->real) (a:real);
                           (real_of_num:num->real)1]
                         (q:(real)list))
                         (x:real) =
                         (real_of_num:num->real)0
                         ==> (?(m:num).
                                  (m:num) <= (SUC:num->num) (n:num) /\
                                  (x:real) = (i:num->real) (m:num))) [16]
            proof
              assume (LENGTH:(real)list->num) (q:(real)list) = (n:num) [17];
              (poly:(real)list->real->real) (q:(real)list) =
              (poly:(real)list->real->real) []
              ==> ~((poly:(real)list->real->real)
                    ((poly_mul:(real)list->(real)list->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    (q:(real)list)) =
                    (poly:(real)list->real->real) [])
              ==> (!(p:(real)list).
                       ~((poly:(real)list->real->real) (p:(real)list) =
                         (poly:(real)list->real->real) []) /\
                       (LENGTH:(real)list->num) (p:(real)list) =
                       (n:num)
                       ==> (?(i:num->real).
                                !(x:real).
                                    (poly:(real)list->real->real)
                                    (p:(real)list)
                                    (x:real) =
                                    (real_of_num:num->real)0
                                    ==> (?(m:num).
                                             (m:num) <= (n:num) /\
                                             (x:real) =
                                             (i:num->real) (m:num))))
              ==> (?(i:num->real).
                       !(x:real).
                           (poly:(real)list->real->real)
                           ((poly_mul:(real)list->(real)list->(real)list)
                            [(real_neg:real->real) (a:real);
                             (real_of_num:num->real)1]
                           (q:(real)list))
                           (x:real) =
                           (real_of_num:num->real)0
                           ==> (?(m:num).
                                    (m:num) <= (SUC:num->num) (n:num) /\
                                    (x:real) = (i:num->real) (m:num))) [18]
              proof
                assume (poly:(real)list->real->real) (q:(real)list) =
                       (poly:(real)list->real->real) [] [19];
              qed
                by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [POLY_MUL; poly; REAL_MUL_RZERO; FUN_EQ_THM]),17,19;
              ~((poly:(real)list->real->real) (q:(real)list) =
                (poly:(real)list->real->real) [])
              ==> ~((poly:(real)list->real->real)
                    ((poly_mul:(real)list->(real)list->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    (q:(real)list)) =
                    (poly:(real)list->real->real) [])
              ==> (!(p:(real)list).
                       ~((poly:(real)list->real->real) (p:(real)list) =
                         (poly:(real)list->real->real) []) /\
                       (LENGTH:(real)list->num) (p:(real)list) =
                       (n:num)
                       ==> (?(i:num->real).
                                !(x:real).
                                    (poly:(real)list->real->real)
                                    (p:(real)list)
                                    (x:real) =
                                    (real_of_num:num->real)0
                                    ==> (?(m:num).
                                             (m:num) <= (n:num) /\
                                             (x:real) =
                                             (i:num->real) (m:num))))
              ==> (?(i:num->real).
                       !(x:real).
                           (poly:(real)list->real->real)
                           ((poly_mul:(real)list->(real)list->(real)list)
                            [(real_neg:real->real) (a:real);
                             (real_of_num:num->real)1]
                           (q:(real)list))
                           (x:real) =
                           (real_of_num:num->real)0
                           ==> (?(m:num).
                                    (m:num) <= (SUC:num->num) (n:num) /\
                                    (x:real) = (i:num->real) (m:num))) [20]
              proof
                assume ~((poly:(real)list->real->real) (q:(real)list) =
                         (poly:(real)list->real->real) []) [21];
                !(i:num->real).
                    (!(x:real).
                         (poly:(real)list->real->real) (q:(real)list)
                         (x:real) =
                         (real_of_num:num->real)0
                         ==> (?(m:num).
                                  (m:num) <= (n:num) /\
                                  (x:real) = (i:num->real) (m:num)))
                    ==> (?(i:num->real).
                             !(x:real).
                                 (poly:(real)list->real->real)
                                 ((poly_mul:(real)list->(real)list->(real)list)
                                  [(real_neg:real->real) (a:real);
                                   (real_of_num:num->real)1]
                                 (q:(real)list))
                                 (x:real) =
                                 (real_of_num:num->real)0
                                 ==> (?(m:num).
                                          (m:num) <=
                                          (SUC:num->num) (n:num) /\
                                          (x:real) =
                                          (i:num->real) (m:num))) [22]
                proof
                  let i be num->real;
                  assume !(x:real).
                             (poly:(real)list->real->real)
                             (q:(real)list)
                             (x:real) =
                             (real_of_num:num->real)0
                             ==> (?(m:num).
                                      (m:num) <= (n:num) /\
                                      (x:real) = (i:num->real) (m:num)) [23];
                  !(x:real).
                      (poly:(real)list->real->real)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                      (x:real) =
                      (real_of_num:num->real)0 \/
                      (poly:(real)list->real->real) (q:(real)list)
                      (x:real) =
                      (real_of_num:num->real)0
                      ==> (?(m:num).
                               ((m:num) = (SUC:num->num) (n:num) \/
                                (m:num) <= (n:num)) /\
                               (x:real) =
                               (if (m:num) = (SUC:num->num) (n:num)
                                then (a:real)
                                else (i:num->real) (m:num))) [24]
                  proof
                    let x be real;
                    (real_add:real->real->real)
                    ((real_neg:real->real) (a:real))
                    ((real_mul:real->real->real) (x:real)
                    ((real_add:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_mul:real->real->real) (x:real)
                    ((real_of_num:num->real)0)))) =
                    (real_of_num:num->real)0
                    ==> (x:real) = (a:real) [25]
                      by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),17,21,23;
                    (poly:(real)list->real->real)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                    (x:real) =
                    (real_of_num:num->real)0
                    ==> ((SUC:num->num) (n:num) =
                         (SUC:num->num) (n:num) \/
                         (SUC:num->num) (n:num) <= (n:num)) /\
                        (x:real) =
                        (if (SUC:num->num) (n:num) =
                            (SUC:num->num) (n:num)
                         then (a:real)
                         else (i:num->real) ((SUC:num->num) (n:num))) [26]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [poly]),17,21,23,25;
                    (poly:(real)list->real->real)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                    (x:real) =
                    (real_of_num:num->real)0
                    ==> (?(m:num).
                             ((m:num) = (SUC:num->num) (n:num) \/
                              (m:num) <= (n:num)) /\
                             (x:real) =
                             (if (m:num) = (SUC:num->num) (n:num)
                              then (a:real)
                              else (i:num->real) (m:num))) [27]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (EXISTS_TAC (parse_term "SUC n")) (MP_TAC th))),17,21,23,26;
                    !(m:num).
                        (x:real) = (i:num->real) (m:num)
                        ==> (m:num) <= (n:num)
                        ==> (?(m:num).
                                 ((m:num) = (SUC:num->num) (n:num) \/
                                  (m:num) <= (n:num)) /\
                                 (x:real) =
                                 (if (m:num) = (SUC:num->num) (n:num)
                                  then (a:real)
                                  else (i:num->real) (m:num))) [28]
                    proof
                      let m be num;
                      assume (x:real) = (i:num->real) (m:num) [29];
                      assume (m:num) <= (n:num) [30];
                      (m:num) = (SUC:num->num) (n:num)
                      ==> (i:num->real) (m:num) = (a:real) [31]
                      proof
                        assume (m:num) = (SUC:num->num) (n:num) [32];
                        (SUC:num->num) (n:num) <= (n:num)
                        ==> (i:num->real) ((SUC:num->num) (n:num)) =
                            (a:real) [33]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),17,21,23,29,32;
                        (m:num) <= (n:num)
                        ==> (i:num->real) ((SUC:num->num) (n:num)) =
                            (a:real) [34]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,21,23,29,32,33;
                        (i:num->real) ((SUC:num->num) (n:num)) =
                        (a:real) [35]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "m:num <= n")),17,21,23,30,29,32,34;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,21,23,30,29,32,35;
                      ~((m:num) = (SUC:num->num) (n:num))
                      ==> (i:num->real) (m:num) = (i:num->real) (m:num) [36]
                      proof
                        assume ~((m:num) = (SUC:num->num) (n:num)) [37];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),17,21,23,30,29,37;
                      (i:num->real) (m:num) =
                      (if (m:num) = (SUC:num->num) (n:num)
                       then (a:real)
                       else (i:num->real) (m:num)) [38]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),17,21,23,30,29,31,36;
                      ((m:num) = (SUC:num->num) (n:num) \/
                       (m:num) <= (n:num)) /\
                      (x:real) =
                      (if (m:num) = (SUC:num->num) (n:num)
                       then (a:real)
                       else (i:num->real) (m:num)) [39]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,21,23,30,29,38;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m:num")),17,21,23,30,29,39;
                    (?(m:num).
                         (m:num) <= (n:num) /\
                         (x:real) = (i:num->real) (m:num))
                    ==> (?(m:num).
                             ((m:num) = (SUC:num->num) (n:num) \/
                              (m:num) <= (n:num)) /\
                             (x:real) =
                             (if (m:num) = (SUC:num->num) (n:num)
                              then (a:real)
                              else (i:num->real) (m:num))) [40]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") STRIP_ASSUME_TAC)),17,21,23,28;
                    (poly:(real)list->real->real) (q:(real)list)
                    (x:real) =
                    (real_of_num:num->real)0
                    ==> (?(m:num).
                             ((m:num) = (SUC:num->num) (n:num) \/
                              (m:num) <= (n:num)) /\
                             (x:real) =
                             (if (m:num) = (SUC:num->num) (n:num)
                              then (a:real)
                              else (i:num->real) (m:num))) [41]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),17,21,23,40;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),17,21,23,27,41;
                  !(x:real).
                      (poly:(real)list->real->real)
                      ((poly_mul:(real)list->(real)list->(real)list)
                       [(real_neg:real->real) (a:real);
                        (real_of_num:num->real)1]
                      (q:(real)list))
                      (x:real) =
                      (real_of_num:num->real)0
                      ==> (?(m:num).
                               (m:num) <= (SUC:num->num) (n:num) /\
                               (x:real) =
                               (\(m:num).
                                    if (m:num) = (SUC:num->num) (n:num)
                                    then (a:real)
                                    else (i:num->real) (m:num))
                               (m:num)) [42]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [POLY_MUL; LE; REAL_ENTIRE])),17,21,23,24;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\m. if m = SUC n then (a:real) else i m")),17,21,23,42;
                (?(i:num->real).
                     !(x:real).
                         (poly:(real)list->real->real) (q:(real)list)
                         (x:real) =
                         (real_of_num:num->real)0
                         ==> (?(m:num).
                                  (m:num) <= (n:num) /\
                                  (x:real) = (i:num->real) (m:num)))
                ==> (?(i:num->real).
                         !(x:real).
                             (poly:(real)list->real->real)
                             ((poly_mul:(real)list->(real)list->(real)list)
                              [(real_neg:real->real) (a:real);
                               (real_of_num:num->real)1]
                             (q:(real)list))
                             (x:real) =
                             (real_of_num:num->real)0
                             ==> (?(m:num).
                                      (m:num) <= (SUC:num->num) (n:num) /\
                                      (x:real) = (i:num->real) (m:num))) [43]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "i:num->real"))),17,21,22;
                (~((poly:(real)list->real->real) (q:(real)list) =
                   (poly:(real)list->real->real) []) /\
                 (LENGTH:(real)list->num) (q:(real)list) = (n:num)
                 ==> (?(i:num->real).
                          !(x:real).
                              (poly:(real)list->real->real)
                              (q:(real)list)
                              (x:real) =
                              (real_of_num:num->real)0
                              ==> (?(m:num).
                                       (m:num) <= (n:num) /\
                                       (x:real) = (i:num->real) (m:num))))
                ==> (?(i:num->real).
                         !(x:real).
                             (poly:(real)list->real->real)
                             ((poly_mul:(real)list->(real)list->(real)list)
                              [(real_neg:real->real) (a:real);
                               (real_of_num:num->real)1]
                             (q:(real)list))
                             (x:real) =
                             (real_of_num:num->real)0
                             ==> (?(m:num).
                                      (m:num) <= (SUC:num->num) (n:num) /\
                                      (x:real) = (i:num->real) (m:num))) [44]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),17,21,43;
                (!(p:(real)list).
                     ~((poly:(real)list->real->real) (p:(real)list) =
                       (poly:(real)list->real->real) []) /\
                     (LENGTH:(real)list->num) (p:(real)list) = (n:num)
                     ==> (?(i:num->real).
                              !(x:real).
                                  (poly:(real)list->real->real)
                                  (p:(real)list)
                                  (x:real) =
                                  (real_of_num:num->real)0
                                  ==> (?(m:num).
                                           (m:num) <= (n:num) /\
                                           (x:real) =
                                           (i:num->real) (m:num))))
                ==> (?(i:num->real).
                         !(x:real).
                             (poly:(real)list->real->real)
                             ((poly_mul:(real)list->(real)list->(real)list)
                              [(real_neg:real->real) (a:real);
                               (real_of_num:num->real)1]
                             (q:(real)list))
                             (x:real) =
                             (real_of_num:num->real)0
                             ==> (?(m:num).
                                      (m:num) <= (SUC:num->num) (n:num) /\
                                      (x:real) = (i:num->real) (m:num))) [45]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "q:real list")))),17,21,44;
              qed
                by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (K ALL_TAC)),17,21,45;
            qed
              by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "poly q = poly []")),17,18,20;
            (LENGTH:(real)list->num)
            ((poly_mul:(real)list->(real)list->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (q:(real)list)) =
            (SUC:num->num) (n:num)
            ==> ~((poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (q:(real)list)) =
                  (poly:(real)list->real->real) [])
            ==> (!(p:(real)list).
                     ~((poly:(real)list->real->real) (p:(real)list) =
                       (poly:(real)list->real->real) []) /\
                     (LENGTH:(real)list->num) (p:(real)list) = (n:num)
                     ==> (?(i:num->real).
                              !(x:real).
                                  (poly:(real)list->real->real)
                                  (p:(real)list)
                                  (x:real) =
                                  (real_of_num:num->real)0
                                  ==> (?(m:num).
                                           (m:num) <= (n:num) /\
                                           (x:real) =
                                           (i:num->real) (m:num))))
            ==> (?(i:num->real).
                     !(x:real).
                         (poly:(real)list->real->real)
                         ((poly_mul:(real)list->(real)list->(real)list)
                          [(real_neg:real->real) (a:real);
                           (real_of_num:num->real)1]
                         (q:(real)list))
                         (x:real) =
                         (real_of_num:num->real)0
                         ==> (?(m:num).
                                  (m:num) <= (SUC:num->num) (n:num) /\
                                  (x:real) = (i:num->real) (m:num))) [46]
              by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [POLY_LENGTH_MUL; SUC_INJ]),16;
            ~((poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              (q:(real)list)) =
              (poly:(real)list->real->real) [])
            ==> (!(p:(real)list).
                     ~((poly:(real)list->real->real) (p:(real)list) =
                       (poly:(real)list->real->real) []) /\
                     (LENGTH:(real)list->num) (p:(real)list) = (n:num)
                     ==> (?(i:num->real).
                              !(x:real).
                                  (poly:(real)list->real->real)
                                  (p:(real)list)
                                  (x:real) =
                                  (real_of_num:num->real)0
                                  ==> (?(m:num).
                                           (m:num) <= (n:num) /\
                                           (x:real) =
                                           (i:num->real) (m:num))))
            ==> (?(i:num->real).
                     !(x:real).
                         (poly:(real)list->real->real)
                         ((poly_mul:(real)list->(real)list->(real)list)
                          [(real_neg:real->real) (a:real);
                           (real_of_num:num->real)1]
                         (q:(real)list))
                         (x:real) =
                         (real_of_num:num->real)0
                         ==> (?(m:num).
                                  (m:num) <= (SUC:num->num) (n:num) /\
                                  (x:real) = (i:num->real) (m:num))) [47]
              by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),14,46;
            (!(p:(real)list).
                 ~((poly:(real)list->real->real) (p:(real)list) =
                   (poly:(real)list->real->real) []) /\
                 (LENGTH:(real)list->num) (p:(real)list) = (n:num)
                 ==> (?(i:num->real).
                          !(x:real).
                              (poly:(real)list->real->real)
                              (p:(real)list)
                              (x:real) =
                              (real_of_num:num->real)0
                              ==> (?(m:num).
                                       (m:num) <= (n:num) /\
                                       (x:real) = (i:num->real) (m:num))))
            ==> (?(i:num->real).
                     !(x:real).
                         (poly:(real)list->real->real)
                         ((poly_mul:(real)list->(real)list->(real)list)
                          [(real_neg:real->real) (a:real);
                           (real_of_num:num->real)1]
                         (q:(real)list))
                         (x:real) =
                         (real_of_num:num->real)0
                         ==> (?(m:num).
                                  (m:num) <= (SUC:num->num) (n:num) /\
                                  (x:real) = (i:num->real) (m:num))) [48]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~(poly ([-- a; &1] ** q) = poly [])")),15,14,47;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_forall)) concl)),5,15,14,48;
          (?(q:(real)list).
               (p:(real)list) =
               (poly_mul:(real)list->(real)list->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
               (q:(real)list))
          ==> (?(i:num->real).
                   !(x:real).
                       (poly:(real)list->real->real) (p:(real)list)
                       (x:real) =
                       (real_of_num:num->real)0
                       ==> (?(m:num).
                                (m:num) <= (SUC:num->num) (n:num) /\
                                (x:real) = (i:num->real) (m:num))) [49]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:real list") SUBST_ALL_TAC)),5,8,7,13;
          (p:(real)list) = [] \/
          (?(q:(real)list).
               (p:(real)list) =
               (poly_mul:(real)list->(real)list->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
               (q:(real)list))
          ==> (?(i:num->real).
                   !(x:real).
                       (poly:(real)list->real->real) (p:(real)list)
                       (x:real) =
                       (real_of_num:num->real)0
                       ==> (?(m:num).
                                (m:num) <= (SUC:num->num) (n:num) /\
                                (x:real) = (i:num->real) (m:num))) [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),5,8,7,12,49;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [POLY_LINEAR_DIVIDES]),5,8,7,50;
        (?(a:real).
             (poly:(real)list->real->real) (p:(real)list) (a:real) =
             (real_of_num:num->real)0)
        ==> (?(i:num->real).
                 !(x:real).
                     (poly:(real)list->real->real) (p:(real)list)
                     (x:real) =
                     (real_of_num:num->real)0
                     ==> (?(m:num).
                              (m:num) <= (SUC:num->num) (n:num) /\
                              (x:real) = (i:num->real) (m:num))) [51]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN MP_TAC)),5,8,7,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "?a. poly p a = &0")),5,8,7,10,51;
      ~(?(a:real).
            (poly:(real)list->real->real) (p:(real)list) (a:real) =
            (real_of_num:num->real)0)
      ==> (?(i:num->real).
               !(x:real).
                   (poly:(real)list->real->real) (p:(real)list)
                   (x:real) =
                   (real_of_num:num->real)0
                   ==> (?(m:num).
                            (m:num) <= (SUC:num->num) (n:num) /\
                            (x:real) = (i:num->real) (m:num))) [52]
      proof
        assume ~(?(a:real).
                     (poly:(real)list->real->real) (p:(real)list)
                     (a:real) =
                     (real_of_num:num->real)0) [53];
        (!(a:real).
             ~((poly:(real)list->real->real) (p:(real)list) (a:real) =
               (real_of_num:num->real)0))
        ==> (?(i:num->real).
                 !(x:real).
                     (poly:(real)list->real->real) (p:(real)list)
                     (x:real) =
                     (real_of_num:num->real)0
                     ==> (?(m:num).
                              (m:num) <= (SUC:num->num) (n:num) /\
                              (x:real) = (i:num->real) (m:num))) [54]
        proof
          assume !(a:real).
                     ~((poly:(real)list->real->real) (p:(real)list)
                       (a:real) =
                       (real_of_num:num->real)0) [55];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),5,8,7,55;
        ~(?(a:real).
              (poly:(real)list->real->real) (p:(real)list) (a:real) =
              (real_of_num:num->real)0)
        ==> (?(i:num->real).
                 !(x:real).
                     (poly:(real)list->real->real) (p:(real)list)
                     (x:real) =
                     (real_of_num:num->real)0
                     ==> (?(m:num).
                              (m:num) <= (SUC:num->num) (n:num) /\
                              (x:real) = (i:num->real) (m:num))) [56]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),5,8,7,54;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(?a. poly p a = &0)")),5,8,7,53,56;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "?a. poly p a = &0")),5,8,7,9,52;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let POLY_ROOTS_INDEX_LENGTH = Miz3_inline.prove
 (`!p. ~(poly p = poly [])
       ==> ?i. !x. (poly p(x) = &0) ==> ?n. n <= LENGTH p /\ (x = i n)`,
  ("@binding:Library/poly.ml:484:4:POLY_ROOTS_INDEX_LENGTH:0", {miz|!(p:(real)list).
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) [])
    ==> (?(i:num->real).
             !(x:real).
                 (poly:(real)list->real->real) (p:(real)list) (x:real) =
                 (real_of_num:num->real)0
                 ==> (?(n:num).
                          (n:num) <=
                          (LENGTH:(real)list->num) (p:(real)list) /\
                          (x:real) = (i:num->real) (n:num))) [1] by MESON_TAC [POLY_ROOTS_INDEX_LEMMA];
|miz}));;

let POLY_ROOTS_FINITE_LEMMA = Miz3_inline.prove
 (`!p. ~(poly p = poly [])
       ==> ?N i. !x. (poly p(x) = &0) ==> ?n:num. n < N /\ (x = i n)`,
  ("@binding:Library/poly.ml:489:4:POLY_ROOTS_FINITE_LEMMA:0", {miz|!(p:(real)list).
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) [])
    ==> (?(N:num) (i:num->real).
             !(x:real).
                 (poly:(real)list->real->real) (p:(real)list) (x:real) =
                 (real_of_num:num->real)0
                 ==> (?(n:num).
                          (n:num) < (N:num) /\
                          (x:real) = (i:num->real) (n:num))) [1] by MESON_TAC [POLY_ROOTS_INDEX_LENGTH; LT_SUC_LE];
|miz}));;

let FINITE_LEMMA = Miz3_inline.prove
 (`!i N P. (!x. P x ==> ?n:num. n < N /\ (x = i n))
           ==> ?a. !x. P x ==> x < a`,
  ("@binding:Library/poly.ml:494:4:FINITE_LEMMA:0", {miz|!(i:num->real) (N:num) (P:real->bool).
    (!(x:real).
         (P:real->bool) (x:real)
         ==> (?(n:num).
                  (n:num) < (N:num) /\ (x:real) = (i:num->real) (n:num)))
    ==> (?(a:real).
             !(x:real).
                 (P:real->bool) (x:real)
                 ==> (real_lt:real->real->bool) (x:real) (a:real)) [1]
proof
  let i be num->real;
  !(P:real->bool).
      ?(a:real).
          (!(x:real). ~(P:real->bool) (x:real))
          ==> (!(x:real).
                   (P:real->bool) (x:real)
                   ==> (real_lt:real->real->bool) (x:real) (a:real)) [2]
    by MESON_TAC [];
  !(P:real->bool).
      ?(a:real).
          (!(x:real).
               (P:real->bool) (x:real)
               ==> (?(n:num).
                        (n:num) < 0 /\ (x:real) = (i:num->real) (n:num)))
          ==> (!(x:real).
                   (P:real->bool) (x:real)
                   ==> (real_lt:real->real->bool) (x:real) (a:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LT]),2;
  !(N:num).
      (!(P:real->bool).
           ?(a:real).
               (!(x:real).
                    (P:real->bool) (x:real)
                    ==> (?(n:num).
                             (n:num) < (N:num) /\
                             (x:real) = (i:num->real) (n:num)))
               ==> (!(x:real).
                        (P:real->bool) (x:real)
                        ==> (real_lt:real->real->bool) (x:real)
                            (a:real)))
      ==> (!(P:real->bool).
               ?(a:real).
                   (!(x:real).
                        (P:real->bool) (x:real)
                        ==> (?(n:num).
                                 (n:num) < (SUC:num->num) (N:num) /\
                                 (x:real) = (i:num->real) (n:num)))
                   ==> (!(x:real).
                            (P:real->bool) (x:real)
                            ==> (real_lt:real->real->bool) (x:real)
                                (a:real))) [4]
  proof
    let N be num;
    assume !(P:real->bool).
               ?(a:real).
                   (!(x:real).
                        (P:real->bool) (x:real)
                        ==> (?(n:num).
                                 (n:num) < (N:num) /\
                                 (x:real) = (i:num->real) (n:num)))
                   ==> (!(x:real).
                            (P:real->bool) (x:real)
                            ==> (real_lt:real->real->bool) (x:real)
                                (a:real)) [5];
    !(P:real->bool).
        ?(a:real).
            (!(x:real).
                 (P:real->bool) (x:real)
                 ==> (?(n:num).
                          (n:num) < (SUC:num->num) (N:num) /\
                          (x:real) = (i:num->real) (n:num)))
            ==> (!(x:real).
                     (P:real->bool) (x:real)
                     ==> (real_lt:real->real->bool) (x:real) (a:real)) [6]
    proof
      let P be real->bool;
      !(a:real).
          ((!(x:real).
                (\(z:real).
                     (P:real->bool) (z:real) /\
                     ~((z:real) = (i:num->real) (N:num)))
                (x:real)
                ==> (?(n:num).
                         (n:num) < (N:num) /\
                         (x:real) = (i:num->real) (n:num)))
           ==> (!(x:real).
                    (\(z:real).
                         (P:real->bool) (z:real) /\
                         ~((z:real) = (i:num->real) (N:num)))
                    (x:real)
                    ==> (real_lt:real->real->bool) (x:real) (a:real)))
          ==> (?(a:real).
                   (!(x:real).
                        (P:real->bool) (x:real)
                        ==> (?(n:num).
                                 (n:num) < (SUC:num->num) (N:num) /\
                                 (x:real) = (i:num->real) (n:num)))
                   ==> (!(x:real).
                            (P:real->bool) (x:real)
                            ==> (real_lt:real->real->bool) (x:real)
                                (a:real))) [7]
      proof
        let a be real;
        assume (!(x:real).
                    (\(z:real).
                         (P:real->bool) (z:real) /\
                         ~((z:real) = (i:num->real) (N:num)))
                    (x:real)
                    ==> (?(n:num).
                             (n:num) < (N:num) /\
                             (x:real) = (i:num->real) (n:num)))
               ==> (!(x:real).
                        (\(z:real).
                             (P:real->bool) (z:real) /\
                             ~((z:real) = (i:num->real) (N:num)))
                        (x:real)
                        ==> (real_lt:real->real->bool) (x:real)
                            (a:real)) [8];
        (!(u:real) (v:real) (x:real).
             (real_lt:real->real->bool) (x:real) (v:real)
             ==> (real_lt:real->real->bool) (x:real)
                 ((real_add:real->real->real)
                  ((real_abs:real->real) (v:real))
                 ((real_add:real->real->real)
                  ((real_abs:real->real) (u:real))
                 ((real_of_num:num->real)1))))
        ==> (!(x:real) (v:real).
                 (real_lt:real->real->bool) (x:real)
                 ((real_add:real->real->real)
                  ((real_abs:real->real) (v:real))
                 ((real_add:real->real->real)
                  ((real_abs:real->real) (x:real))
                 ((real_of_num:num->real)1))))
        ==> ((!(x:real).
                  (P:real->bool) (x:real) /\
                  ~((x:real) = (i:num->real) (N:num))
                  ==> (?(n:num).
                           (n:num) < (N:num) /\
                           (x:real) = (i:num->real) (n:num)))
             ==> (!(x:real).
                      (P:real->bool) (x:real) /\
                      ~((x:real) = (i:num->real) (N:num))
                      ==> (real_lt:real->real->bool) (x:real) (a:real)))
        ==> (!(x:real).
                 (P:real->bool) (x:real)
                 ==> (?(n:num).
                          ((n:num) = (N:num) \/ (n:num) < (N:num)) /\
                          (x:real) = (i:num->real) (n:num)))
        ==> (!(x:real).
                 (P:real->bool) (x:real)
                 ==> (real_lt:real->real->bool) (x:real)
                     ((real_add:real->real->real)
                      ((real_abs:real->real) (a:real))
                     ((real_add:real->real->real)
                      ((real_abs:real->real) ((i:num->real) (N:num)))
                     ((real_of_num:num->real)1)))) [9] from MESON_TAC [];
        (!(x:real) (v:real).
             (real_lt:real->real->bool) (x:real)
             ((real_add:real->real->real)
              ((real_abs:real->real) (v:real))
             ((real_add:real->real->real)
              ((real_abs:real->real) (x:real))
             ((real_of_num:num->real)1))))
        ==> ((!(x:real).
                  (P:real->bool) (x:real) /\
                  ~((x:real) = (i:num->real) (N:num))
                  ==> (?(n:num).
                           (n:num) < (N:num) /\
                           (x:real) = (i:num->real) (n:num)))
             ==> (!(x:real).
                      (P:real->bool) (x:real) /\
                      ~((x:real) = (i:num->real) (N:num))
                      ==> (real_lt:real->real->bool) (x:real) (a:real)))
        ==> (!(x:real).
                 (P:real->bool) (x:real)
                 ==> (?(n:num).
                          ((n:num) = (N:num) \/ (n:num) < (N:num)) /\
                          (x:real) = (i:num->real) (n:num)))
        ==> (!(x:real).
                 (P:real->bool) (x:real)
                 ==> (real_lt:real->real->bool) (x:real)
                     ((real_add:real->real->real)
                      ((real_abs:real->real) (a:real))
                     ((real_add:real->real->real)
                      ((real_abs:real->real) ((i:num->real) (N:num)))
                     ((real_of_num:num->real)1)))) [10]
          by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (REAL_ARITH (parse_term "!u v x. x < v ==> x < abs(v) + abs(u) + &1"))),9;
        ((!(x:real).
              (P:real->bool) (x:real) /\
              ~((x:real) = (i:num->real) (N:num))
              ==> (?(n:num).
                       (n:num) < (N:num) /\
                       (x:real) = (i:num->real) (n:num)))
         ==> (!(x:real).
                  (P:real->bool) (x:real) /\
                  ~((x:real) = (i:num->real) (N:num))
                  ==> (real_lt:real->real->bool) (x:real) (a:real)))
        ==> (!(x:real).
                 (P:real->bool) (x:real)
                 ==> (?(n:num).
                          ((n:num) = (N:num) \/ (n:num) < (N:num)) /\
                          (x:real) = (i:num->real) (n:num)))
        ==> (!(x:real).
                 (P:real->bool) (x:real)
                 ==> (real_lt:real->real->bool) (x:real)
                     ((real_add:real->real->real)
                      ((real_abs:real->real) (a:real))
                     ((real_add:real->real->real)
                      ((real_abs:real->real) ((i:num->real) (N:num)))
                     ((real_of_num:num->real)1)))) [11]
          by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (REAL_ARITH (parse_term "!x v. x < abs(v) + abs(x) + &1"))),10;
        ((!(x:real).
              (\(z:real).
                   (P:real->bool) (z:real) /\
                   ~((z:real) = (i:num->real) (N:num)))
              (x:real)
              ==> (?(n:num).
                       (n:num) < (N:num) /\
                       (x:real) = (i:num->real) (n:num)))
         ==> (!(x:real).
                  (\(z:real).
                       (P:real->bool) (z:real) /\
                       ~((z:real) = (i:num->real) (N:num)))
                  (x:real)
                  ==> (real_lt:real->real->bool) (x:real) (a:real)))
        ==> (!(x:real).
                 (P:real->bool) (x:real)
                 ==> (?(n:num).
                          (n:num) < (SUC:num->num) (N:num) /\
                          (x:real) = (i:num->real) (n:num)))
        ==> (!(x:real).
                 (P:real->bool) (x:real)
                 ==> (real_lt:real->real->bool) (x:real)
                     ((real_add:real->real->real)
                      ((real_abs:real->real) (a:real))
                     ((real_add:real->real->real)
                      ((real_abs:real->real) ((i:num->real) (N:num)))
                     ((real_of_num:num->real)1)))) [12]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LT])),11;
        (!(x:real).
             (P:real->bool) (x:real)
             ==> (?(n:num).
                      (n:num) < (SUC:num->num) (N:num) /\
                      (x:real) = (i:num->real) (n:num)))
        ==> (!(x:real).
                 (P:real->bool) (x:real)
                 ==> (real_lt:real->real->bool) (x:real)
                     ((real_add:real->real->real)
                      ((real_abs:real->real) (a:real))
                     ((real_add:real->real->real)
                      ((real_abs:real->real) ((i:num->real) (N:num)))
                     ((real_of_num:num->real)1)))) [13]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC)),8,12;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "abs(a) + abs(i(N:num)) + &1"))),8,13;
      (?(a:real).
           (!(x:real).
                (\(z:real).
                     (P:real->bool) (z:real) /\
                     ~((z:real) = (i:num->real) (N:num)))
                (x:real)
                ==> (?(n:num).
                         (n:num) < (N:num) /\
                         (x:real) = (i:num->real) (n:num)))
           ==> (!(x:real).
                    (\(z:real).
                         (P:real->bool) (z:real) /\
                         ~((z:real) = (i:num->real) (N:num)))
                    (x:real)
                    ==> (real_lt:real->real->bool) (x:real) (a:real)))
      ==> (?(a:real).
               (!(x:real).
                    (P:real->bool) (x:real)
                    ==> (?(n:num).
                             (n:num) < (SUC:num->num) (N:num) /\
                             (x:real) = (i:num->real) (n:num)))
               ==> (!(x:real).
                        (P:real->bool) (x:real)
                        ==> (real_lt:real->real->bool) (x:real)
                            (a:real))) [14]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "a:real")))),7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  ((o) MP_TAC (SPEC (parse_term "\\z. P z /\\ ~(z = (i:num->real) N)")))),5,14;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),5,6;
  !(N:num) (P:real->bool).
      ?(a:real).
          (!(x:real).
               (P:real->bool) (x:real)
               ==> (?(n:num).
                        (n:num) < (N:num) /\
                        (x:real) = (i:num->real) (n:num)))
          ==> (!(x:real).
                   (P:real->bool) (x:real)
                   ==> (real_lt:real->real->bool) (x:real) (a:real)) [15]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [RIGHT_IMP_EXISTS_THM]),15;
|miz}));;

let POLY_ROOTS_FINITE = Miz3_inline.prove
 (`!p. ~(poly p = poly []) <=>
       ?N i. !x. (poly p(x) = &0) ==> ?n:num. n < N /\ (x = i n)`,
  ("@binding:Library/poly.ml:508:4:POLY_ROOTS_FINITE:0", {miz|!(p:(real)list).
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) []) =
    (?(N:num) (i:num->real).
         !(x:real).
             (poly:(real)list->real->real) (p:(real)list) (x:real) =
             (real_of_num:num->real)0
             ==> (?(n:num).
                      (n:num) < (N:num) /\
                      (x:real) = (i:num->real) (n:num))) [1]
proof
  let p be (real)list;
  ~((poly:(real)list->real->real) (p:(real)list) =
    (poly:(real)list->real->real) [])
  ==> (?(N:num) (i:num->real).
           !(x:real).
               (poly:(real)list->real->real) (p:(real)list) (x:real) =
               (real_of_num:num->real)0
               ==> (?(n:num).
                        (n:num) < (N:num) /\
                        (x:real) = (i:num->real) (n:num))) [2]
    by REWRITE_TAC [POLY_ROOTS_FINITE_LEMMA];
  (!(i:num->real) (N:num).
       (!(x:real).
            (poly:(real)list->real->real) (p:(real)list) (x:real) =
            (real_of_num:num->real)0
            ==> (?(n:num).
                     (n:num) < (N:num) /\
                     (x:real) = (i:num->real) (n:num)))
       ==> (?(a:real).
                !(x:real).
                    (poly:(real)list->real->real) (p:(real)list)
                    (x:real) =
                    (real_of_num:num->real)0
                    ==> (real_lt:real->real->bool) (x:real) (a:real)))
  ==> (!(N:num) (i:num->real).
           (!(x:real).
                (poly:(real)list->real->real) (p:(real)list) (x:real) =
                (real_of_num:num->real)0
                ==> (?(n:num).
                         (n:num) < (N:num) /\
                         (x:real) = (i:num->real) (n:num)))
           ==> (?(x:real).
                    ~((poly:(real)list->real->real) (p:(real)list)
                      (x:real) =
                      (real_of_num:num->real)0))) [3]
    from MESON_TAC [REAL_LT_REFL];
  (!(i:num->real) (N:num).
       (!(x:real).
            (\(x:real).
                 (poly:(real)list->real->real) (p:(real)list) (x:real) =
                 (real_of_num:num->real)0)
            (x:real)
            ==> (?(n:num).
                     (n:num) < (N:num) /\
                     (x:real) = (i:num->real) (n:num)))
       ==> (?(a:real).
                !(x:real).
                    (\(x:real).
                         (poly:(real)list->real->real) (p:(real)list)
                         (x:real) =
                         (real_of_num:num->real)0)
                    (x:real)
                    ==> (real_lt:real->real->bool) (x:real) (a:real)))
  ==> (!(N:num) (i:num->real).
           (!(x:real).
                (poly:(real)list->real->real) (p:(real)list) (x:real) =
                (real_of_num:num->real)0
                ==> (?(n:num).
                         (n:num) < (N:num) /\
                         (x:real) = (i:num->real) (n:num)))
           ==> (?(x:real).
                    ~((poly:(real)list->real->real) (p:(real)list)
                      (x:real) =
                      (real_of_num:num->real)0))) [4]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),3;
  !(N:num) (i:num->real).
      (!(x:real).
           (poly:(real)list->real->real) (p:(real)list) (x:real) =
           (real_of_num:num->real)0
           ==> (?(n:num).
                    (n:num) < (N:num) /\
                    (x:real) = (i:num->real) (n:num)))
      ==> (?(x:real).
               ~((poly:(real)list->real->real) (p:(real)list) (x:real) =
                 (real_of_num:num->real)0)) [5] by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (GENL [parse_term "i:num->real"; parse_term "N:num"]
     (SPECL
        [parse_term "i:num->real";
        parse_term "N:num";
        parse_term "\\x. poly p x = &0"] FINITE_LEMMA))),4;
  (?(N:num) (i:num->real).
       !(x:real).
           (poly:(real)list->real->real) (p:(real)list) (x:real) =
           (real_of_num:num->real)0
           ==> (?(n:num).
                    (n:num) < (N:num) /\
                    (x:real) = (i:num->real) (n:num)))
  ==> ~((poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real) []) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; LEFT_IMP_EXISTS_THM; NOT_FORALL_THM; poly]),5;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,6;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence get entirety and cancellation for polynomials.                      *)
(* ------------------------------------------------------------------------- *)

let POLY_ENTIRE_LEMMA = Miz3_inline.prove
 (`!p q. ~(poly p = poly []) /\ ~(poly q = poly [])
         ==> ~(poly (p ** q) = poly [])`,
  ("@binding:Library/poly.ml:521:4:POLY_ENTIRE_LEMMA:0", {miz|!(p:(real)list) (q:(real)list).
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) []) /\
    ~((poly:(real)list->real->real) (q:(real)list) =
      (poly:(real)list->real->real) [])
    ==> ~((poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
          (q:(real)list)) =
          (poly:(real)list->real->real) []) [1]
proof
  let p q be (real)list;
  !(N2:num) (i2:num->real).
      (!(x:real).
           (poly:(real)list->real->real) (q:(real)list) (x:real) =
           (real_of_num:num->real)0
           ==> (?(n:num).
                    (n:num) < (N2:num) /\
                    (x:real) = (i2:num->real) (n:num)))
      ==> (?(N:num) (i:num->real).
               !(x:real).
                   (poly:(real)list->real->real) (p:(real)list)
                   (x:real) =
                   (real_of_num:num->real)0
                   ==> (?(n:num).
                            (n:num) < (N:num) /\
                            (x:real) = (i:num->real) (n:num)))
      ==> (?(N:num) (i:num->real).
               !(x:real).
                   (poly:(real)list->real->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    (p:(real)list)
                   (q:(real)list))
                   (x:real) =
                   (real_of_num:num->real)0
                   ==> (?(n:num).
                            (n:num) < (N:num) /\
                            (x:real) = (i:num->real) (n:num))) [2]
  proof
    let N2 be num;
    let i2 be num->real;
    assume !(x:real).
               (poly:(real)list->real->real) (q:(real)list) (x:real) =
               (real_of_num:num->real)0
               ==> (?(n:num).
                        (n:num) < (N2:num) /\
                        (x:real) = (i2:num->real) (n:num)) [3];
    !(N1:num) (i1:num->real).
        (!(x:real).
             (poly:(real)list->real->real) (p:(real)list) (x:real) =
             (real_of_num:num->real)0
             ==> (?(n:num).
                      (n:num) < (N1:num) /\
                      (x:real) = (i1:num->real) (n:num)))
        ==> (?(N:num) (i:num->real).
                 !(x:real).
                     (poly:(real)list->real->real)
                     ((poly_mul:(real)list->(real)list->(real)list)
                      (p:(real)list)
                     (q:(real)list))
                     (x:real) =
                     (real_of_num:num->real)0
                     ==> (?(n:num).
                              (n:num) < (N:num) /\
                              (x:real) = (i:num->real) (n:num))) [4]
    proof
      let N1 be num;
      let i1 be num->real;
      assume !(x:real).
                 (poly:(real)list->real->real) (p:(real)list) (x:real) =
                 (real_of_num:num->real)0
                 ==> (?(n:num).
                          (n:num) < (N1:num) /\
                          (x:real) = (i1:num->real) (n:num)) [5];
      !(x:real).
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
          (q:(real)list))
          (x:real) =
          (real_of_num:num->real)0
          ==> (?(n:num).
                   (n:num) < (N1:num) + (N2:num) /\
                   (x:real) =
                   (\(n:num).
                        if (n:num) < (N1:num)
                        then (i1:num->real) (n:num)
                        else (i2:num->real) ((n:num) - (N1:num)))
                   (n:num)) [6]
      proof
        let x be real;
        !(n:num).
            (n:num) < (N1:num) /\ (x:real) = (i1:num->real) (n:num)
            ==> (?(n:num).
                     (n:num) < (N1:num) + (N2:num) /\
                     (x:real) =
                     (if (n:num) < (N1:num)
                      then (i1:num->real) (n:num)
                      else (i2:num->real) ((n:num) - (N1:num)))) [7]
        proof
          let n be num;
          assume (n:num) < (N1:num) /\
                 (x:real) = (i1:num->real) (n:num) [8];
          (n:num) < (N1:num) ==> (n:num) < (N1:num) + (N2:num) [9]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),3,5,8;
          (n:num) < (N1:num) + (N2:num) [10]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC CONJUNCT1)),3,5,8,9;
          (n:num) < (N1:num) + (N2:num) /\
          (x:real) =
          (if (n:num) < (N1:num)
           then (i1:num->real) (n:num)
           else (i2:num->real) ((n:num) - (N1:num))) [11]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,8,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "n:num")),3,5,8,11;
        !(n:num).
            (n:num) < (N2:num) /\ (x:real) = (i2:num->real) (n:num)
            ==> (?(n:num).
                     (n:num) < (N1:num) + (N2:num) /\
                     (x:real) =
                     (if (n:num) < (N1:num)
                      then (i1:num->real) (n:num)
                      else (i2:num->real) ((n:num) - (N1:num)))) [12]
        proof
          let n be num;
          assume (n:num) < (N2:num) /\
                 (x:real) = (i2:num->real) (n:num) [13];
          (n:num) = ((N1:num) + (n:num)) - (N1:num) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),3,5,13;
          (i2:num->real) (n:num) =
          (i2:num->real) (((N1:num) + (n:num)) - (N1:num)) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),3,5,13,14;
          (i2:num->real) (n:num) =
          (if (N1:num) + (n:num) < (N1:num)
           then (i1:num->real) ((N1:num) + (n:num))
           else (i2:num->real) (((N1:num) + (n:num)) - (N1:num))) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "~(m + n < m:num)")]),3,5,13,15;
          (N1:num) + (n:num) < (N1:num) + (N2:num) /\
          (x:real) =
          (if (N1:num) + (n:num) < (N1:num)
           then (i1:num->real) ((N1:num) + (n:num))
           else (i2:num->real) (((N1:num) + (n:num)) - (N1:num))) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LT_ADD_LCANCEL]),3,5,13,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "N1 + n:num")),3,5,13,17;
        (poly:(real)list->real->real) (p:(real)list) (x:real) =
        (real_of_num:num->real)0 \/
        (poly:(real)list->real->real) (q:(real)list) (x:real) =
        (real_of_num:num->real)0
        ==> (?(n:num).
                 (n:num) < (N1:num) + (N2:num) /\
                 (x:real) =
                 (if (n:num) < (N1:num)
                  then (i1:num->real) (n:num)
                  else (i2:num->real) ((n:num) - (N1:num)))) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (DISCH_THEN
  (DISJ_CASES_THEN (ANTE_RES_THEN (X_CHOOSE_TAC (parse_term "n:num"))))),3,5,7,12;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ENTIRE; POLY_MUL])),3,5,18;
      ?(i:num->real).
          !(x:real).
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               (p:(real)list)
              (q:(real)list))
              (x:real) =
              (real_of_num:num->real)0
              ==> (?(n:num).
                       (n:num) < (N1:num) + (N2:num) /\
                       (x:real) = (i:num->real) (n:num)) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\n:num. if n < N1 then i1(n):real else i2(n - N1)")),3,5,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "N1 + N2:num")),3,5,19;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "N1:num")
     (X_CHOOSE_TAC (parse_term "i1:num->real")))),3,4;
  (?(N:num) (i:num->real).
       !(x:real).
           (poly:(real)list->real->real) (q:(real)list) (x:real) =
           (real_of_num:num->real)0
           ==> (?(n:num).
                    (n:num) < (N:num) /\
                    (x:real) = (i:num->real) (n:num)))
  ==> (?(N:num) (i:num->real).
           !(x:real).
               (poly:(real)list->real->real) (p:(real)list) (x:real) =
               (real_of_num:num->real)0
               ==> (?(n:num).
                        (n:num) < (N:num) /\
                        (x:real) = (i:num->real) (n:num)))
  ==> (?(N:num) (i:num->real).
           !(x:real).
               (poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                (p:(real)list)
               (q:(real)list))
               (x:real) =
               (real_of_num:num->real)0
               ==> (?(n:num).
                        (n:num) < (N:num) /\
                        (x:real) = (i:num->real) (n:num))) [20] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "N2:num")
     (X_CHOOSE_TAC (parse_term "i2:num->real")))),2;
  (?(N:num) (i:num->real).
       !(x:real).
           (poly:(real)list->real->real) (p:(real)list) (x:real) =
           (real_of_num:num->real)0
           ==> (?(n:num).
                    (n:num) < (N:num) /\
                    (x:real) = (i:num->real) (n:num))) /\
  (?(N:num) (i:num->real).
       !(x:real).
           (poly:(real)list->real->real) (q:(real)list) (x:real) =
           (real_of_num:num->real)0
           ==> (?(n:num).
                    (n:num) < (N:num) /\
                    (x:real) = (i:num->real) (n:num)))
  ==> (?(N:num) (i:num->real).
           !(x:real).
               (poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                (p:(real)list)
               (q:(real)list))
               (x:real) =
               (real_of_num:num->real)0
               ==> (?(n:num).
                        (n:num) < (N:num) /\
                        (x:real) = (i:num->real) (n:num))) [21]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN MP_TAC)),20;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [POLY_ROOTS_FINITE]),21;
|miz}));;

let POLY_ENTIRE = Miz3_inline.prove
 (`!p q. (poly (p ** q) = poly []) <=>
         (poly p = poly []) \/ (poly q = poly [])`,
  ("@binding:Library/poly.ml:538:4:POLY_ENTIRE:0", {miz|!(p:(real)list) (q:(real)list).
    ((poly:(real)list->real->real)
     ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
     (q:(real)list)) =
     (poly:(real)list->real->real) []) =
    ((poly:(real)list->real->real) (p:(real)list) =
     (poly:(real)list->real->real) [] \/
     (poly:(real)list->real->real) (q:(real)list) =
     (poly:(real)list->real->real) []) [1]
proof
  let p q be (real)list;
  (poly:(real)list->real->real)
  ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
  (q:(real)list)) =
  (poly:(real)list->real->real) []
  ==> (poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) [] \/
      (poly:(real)list->real->real) (q:(real)list) =
      (poly:(real)list->real->real) [] [2]
    by MESON_TAC [POLY_ENTIRE_LEMMA];
  (!(x:real).
       (poly:(real)list->real->real) (p:(real)list) (x:real) =
       (poly:(real)list->real->real) [] (x:real))
  ==> (!(x:real).
           (real_mul:real->real->real)
           ((poly:(real)list->real->real) (p:(real)list) (x:real))
           ((poly:(real)list->real->real) (q:(real)list) (x:real)) =
           (poly:(real)list->real->real) [] (x:real)) [3]
  proof
    assume !(x:real).
               (poly:(real)list->real->real) (p:(real)list) (x:real) =
               (poly:(real)list->real->real) [] (x:real) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_MUL_RZERO; REAL_MUL_LZERO; poly]),4;
  (!(x:real).
       (poly:(real)list->real->real) (q:(real)list) (x:real) =
       (poly:(real)list->real->real) [] (x:real))
  ==> (!(x:real).
           (real_mul:real->real->real)
           ((poly:(real)list->real->real) (p:(real)list) (x:real))
           ((poly:(real)list->real->real) (q:(real)list) (x:real)) =
           (poly:(real)list->real->real) [] (x:real)) [5]
  proof
    assume !(x:real).
               (poly:(real)list->real->real) (q:(real)list) (x:real) =
               (poly:(real)list->real->real) [] (x:real) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_MUL_RZERO; REAL_MUL_LZERO; poly]),6;
  (!(x:real).
       (poly:(real)list->real->real) (p:(real)list) (x:real) =
       (poly:(real)list->real->real) [] (x:real)) \/
  (!(x:real).
       (poly:(real)list->real->real) (q:(real)list) (x:real) =
       (poly:(real)list->real->real) [] (x:real))
  ==> (!(x:real).
           (real_mul:real->real->real)
           ((poly:(real)list->real->real) (p:(real)list) (x:real))
           ((poly:(real)list->real->real) (q:(real)list) (x:real)) =
           (poly:(real)list->real->real) [] (x:real)) [7]
    by MIZ3_HOL_BRANCHES [] 2 (STRIP_TAC),3,5;
  (poly:(real)list->real->real) (p:(real)list) =
  (poly:(real)list->real->real) [] \/
  (poly:(real)list->real->real) (q:(real)list) =
  (poly:(real)list->real->real) []
  ==> (poly:(real)list->real->real)
      ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
      (q:(real)list)) =
      (poly:(real)list->real->real) [] [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_MUL]),7;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,8;
|miz}));;

let POLY_MUL_LCANCEL = Miz3_inline.prove
 (`!p q r. (poly (p ** q) = poly (p ** r)) <=>
           (poly p = poly []) \/ (poly q = poly r)`,
  ("@binding:Library/poly.ml:546:4:POLY_MUL_LCANCEL:0", {miz|!(p:(real)list) (q:(real)list) (r:(real)list).
    ((poly:(real)list->real->real)
     ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
     (q:(real)list)) =
     (poly:(real)list->real->real)
     ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
     (r:(real)list))) =
    ((poly:(real)list->real->real) (p:(real)list) =
     (poly:(real)list->real->real) [] \/
     (poly:(real)list->real->real) (q:(real)list) =
     (poly:(real)list->real->real) (r:(real)list)) [1]
proof
  !(p:(real)list) (q:(real)list) (r:(real)list).
      ((poly:(real)list->real->real) (p:(real)list) =
       (poly:(real)list->real->real) [] \/
       (poly:(real)list->real->real)
       ((poly_add:(real)list->(real)list->(real)list) (q:(real)list)
       ((poly_neg:(real)list->(real)list) (r:(real)list))) =
       (poly:(real)list->real->real) []) =
      ((poly:(real)list->real->real)
       ((poly_add:(real)list->(real)list->(real)list) (p:(real)list)
       ((poly_neg:(real)list->(real)list) [])) =
       (poly:(real)list->real->real) [] \/
       (poly:(real)list->real->real)
       ((poly_add:(real)list->(real)list->(real)list) (q:(real)list)
       ((poly_neg:(real)list->(real)list) (r:(real)list))) =
       (poly:(real)list->real->real) []) [2]
    by exec_tactic "let lemma1 =\n  prove\n    ((parse_term \"!p q. (poly (p ++ neg q) = poly []) <=> (poly p = poly q)\"),\n      (then_ (REWRITE_TAC [FUN_EQ_THM; POLY_ADD; POLY_NEG; poly])\n         (REWRITE_TAC [REAL_ARITH (parse_term \"(p + --q = &0) <=> (p = q)\")]))) in\nREWRITE_TAC [lemma1]";
  !(p:(real)list) (q:(real)list) (r:(real)list).
      ((poly:(real)list->real->real)
       ((poly_add:(real)list->(real)list->(real)list)
        ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
        (q:(real)list))
       ((poly_neg:(real)list->(real)list)
       ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
       (r:(real)list)))) =
       (poly:(real)list->real->real) []) =
      ((poly:(real)list->real->real)
       ((poly_add:(real)list->(real)list->(real)list) (p:(real)list)
       ((poly_neg:(real)list->(real)list) [])) =
       (poly:(real)list->real->real) [] \/
       (poly:(real)list->real->real)
       ((poly_add:(real)list->(real)list->(real)list) (q:(real)list)
       ((poly_neg:(real)list->(real)list) (r:(real)list))) =
       (poly:(real)list->real->real) []) [3]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma2 =\n  prove\n    ((parse_term\n        \"!p q r. poly (p ** q ++ neg(p ** r)) = poly (p ** (q ++ neg(r)))\"),\n      (then_ (REWRITE_TAC [FUN_EQ_THM; POLY_ADD; POLY_NEG; POLY_MUL])\n         REAL_ARITH_TAC)) in\nREWRITE_TAC [lemma2; POLY_ENTIRE]"),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma1 =\n  prove\n    ((parse_term \"!p q. (poly (p ++ neg q) = poly []) <=> (poly p = poly q)\"),\n      (then_ (REWRITE_TAC [FUN_EQ_THM; POLY_ADD; POLY_NEG; poly])\n         (REWRITE_TAC [REAL_ARITH (parse_term \"(p + --q = &0) <=> (p = q)\")]))) in\nONCE_REWRITE_TAC [GSYM lemma1]"),3;
|miz}));;

let POLY_EXP_EQ_0 = Miz3_inline.prove
 (`!p n. (poly (p exp n) = poly []) <=> (poly p = poly []) /\ ~(n = 0)`,
  ("@binding:Library/poly.ml:561:4:POLY_EXP_EQ_0:0", {miz|!(p:(real)list) (n:num).
    ((poly:(real)list->real->real)
     ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num)) =
     (poly:(real)list->real->real) []) =
    ((poly:(real)list->real->real) (p:(real)list) =
     (poly:(real)list->real->real) [] /\
     ~((n:num) = 0)) [1]
proof
  let p be (real)list;
  let n be num;
  !(x:real).
      ((poly:(real)list->real->real)
       ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num))
       (x:real) =
       (real_of_num:num->real)0) =
      ((poly:(real)list->real->real) (p:(real)list) (x:real) =
       (real_of_num:num->real)0 /\
       ~((n:num) = 0)) [2]
  proof
    let x be real;
    ((poly:(real)list->real->real)
     ((poly_exp:(real)list->num->(real)list) (p:(real)list) 0)
     (x:real) =
     (real_of_num:num->real)0) =
    ((poly:(real)list->real->real) (p:(real)list) (x:real) =
     (real_of_num:num->real)0 /\
     ~(0 = 0)) [3] by REWRITE_TAC
  [poly_exp;
  poly;
  REAL_MUL_RZERO;
  REAL_ADD_RID;
  REAL_OF_NUM_EQ;
  ARITH;
  NOT_SUC];
    !(n:num).
        ((poly:(real)list->real->real)
         ((poly_exp:(real)list->num->(real)list) (p:(real)list)
         (n:num))
         (x:real) =
         (real_of_num:num->real)0) =
        ((poly:(real)list->real->real) (p:(real)list) (x:real) =
         (real_of_num:num->real)0 /\
         ~((n:num) = 0))
        ==> ((poly:(real)list->real->real)
             ((poly_exp:(real)list->num->(real)list) (p:(real)list)
             ((SUC:num->num) (n:num)))
             (x:real) =
             (real_of_num:num->real)0) =
            ((poly:(real)list->real->real) (p:(real)list) (x:real) =
             (real_of_num:num->real)0 /\
             ~((SUC:num->num) (n:num) = 0)) [4]
    proof
      let n be num;
      assume ((poly:(real)list->real->real)
              ((poly_exp:(real)list->num->(real)list) (p:(real)list)
              (n:num))
              (x:real) =
              (real_of_num:num->real)0) =
             ((poly:(real)list->real->real) (p:(real)list) (x:real) =
              (real_of_num:num->real)0 /\
              ~((n:num) = 0)) [5];
      ((poly:(real)list->real->real) (p:(real)list) (x:real) =
       (real_of_num:num->real)0 \/
       (poly:(real)list->real->real) (p:(real)list) (x:real) =
       (real_of_num:num->real)0 /\
       ~((n:num) = 0)) =
      (poly:(real)list->real->real) (p:(real)list) (x:real) =
      (real_of_num:num->real)0 [6]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC TAUT),5;
      ((poly:(real)list->real->real)
       ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
       ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num)))
       (x:real) =
       (real_of_num:num->real)0) =
      (poly:(real)list->real->real) (p:(real)list) (x:real) =
      (real_of_num:num->real)0 [7]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [POLY_MUL; poly; REAL_ENTIRE]),5,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [poly_exp;
  poly;
  REAL_MUL_RZERO;
  REAL_ADD_RID;
  REAL_OF_NUM_EQ;
  ARITH;
  NOT_SUC]),5,7;
    !(n:num).
        ((poly:(real)list->real->real)
         ((poly_exp:(real)list->num->(real)list) (p:(real)list)
         (n:num))
         (x:real) =
         (real_of_num:num->real)0) =
        ((poly:(real)list->real->real) (p:(real)list) (x:real) =
         (real_of_num:num->real)0 /\
         ~((n:num) = 0)) [8] by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),8;
  (\(x:real).
       (poly:(real)list->real->real)
       ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num))
       (x:real) =
       (real_of_num:num->real)0) =
  (\(x:real).
       (poly:(real)list->real->real) (p:(real)list) (x:real) =
       (real_of_num:num->real)0 /\
       ~((n:num) = 0)) [9] by MIZ3_HOL_BRANCHES [] 1 (ABS_TAC),2;
  (!(x:real).
       (poly:(real)list->real->real)
       ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num))
       (x:real) =
       (real_of_num:num->real)0) =
  (!(x:real).
       (poly:(real)list->real->real) (p:(real)list) (x:real) =
       (real_of_num:num->real)0 /\
       ~((n:num) = 0)) [10] by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),9;
  (!(x:real).
       (poly:(real)list->real->real)
       ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num))
       (x:real) =
       (real_of_num:num->real)0) =
  ((!(x:real).
        (poly:(real)list->real->real) (p:(real)list) (x:real) =
        (real_of_num:num->real)0) /\
   ~((n:num) = 0)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_AND_FORALL_THM]),10;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; poly]),11;
|miz}));;

let POLY_PRIME_EQ_0 = Miz3_inline.prove
 (`!a. ~(poly [a ; &1] = poly [])`,
  ("@binding:Library/poly.ml:571:4:POLY_PRIME_EQ_0:0", {miz|!(a:real).
    ~((poly:(real)list->real->real)
      [(a:real); (real_of_num:num->real)1] =
      (poly:(real)list->real->real) []) [1]
proof
  let a be real;
  (real_add:real->real->real) (a:real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real) ((real_of_num:num->real)1) (a:real))
  ((real_add:real->real->real) ((real_of_num:num->real)1)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real) ((real_of_num:num->real)1) (a:real))
  ((real_of_num:num->real)0)))) =
  (real_of_num:num->real)0
  ==> (F:bool) [2] by REAL_ARITH_TAC;
  ~(!(x:real).
        (real_add:real->real->real) (a:real)
        ((real_mul:real->real->real) (x:real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_mul:real->real->real) (x:real)
        ((real_of_num:num->real)0)))) =
        (real_of_num:num->real)0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "&1 - a")))),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; poly]),3;
|miz}));;

let POLY_EXP_PRIME_EQ_0 = Miz3_inline.prove
 (`!a n. ~(poly ([a ; &1] exp n) = poly [])`,
  ("@binding:Library/poly.ml:577:4:POLY_EXP_PRIME_EQ_0:0", {miz|!(a:real) (n:num).
    ~((poly:(real)list->real->real)
      ((poly_exp:(real)list->num->(real)list)
       [(a:real); (real_of_num:num->real)1]
      (n:num)) =
      (poly:(real)list->real->real) []) [1] by MESON_TAC [POLY_EXP_EQ_0; POLY_PRIME_EQ_0];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Can also prove a more "constructive" notion of polynomial being trivial.  *)
(* ------------------------------------------------------------------------- *)

let POLY_ZERO_LEMMA = Miz3_inline.prove
 (`!h t. (poly (CONS h t) = poly []) ==> (h = &0) /\ (poly t = poly [])`,
  ("@binding:Library/poly.ml:585:4:POLY_ZERO_LEMMA:0", {miz|!(h:real) (t:(real)list).
    (poly:(real)list->real->real)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
    (poly:(real)list->real->real) []
    ==> (h:real) = (real_of_num:num->real)0 /\
        (poly:(real)list->real->real) (t:(real)list) =
        (poly:(real)list->real->real) [] [1]
proof
  let h be real;
  let t be (real)list;
  (h:real) = (real_of_num:num->real)0
  ==> (!(x:real).
           (real_add:real->real->real) (h:real)
           ((real_mul:real->real->real) (x:real)
           ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
           (real_of_num:num->real)0)
  ==> (h:real) = (real_of_num:num->real)0 /\
      (!(x:real).
           (poly:(real)list->real->real) (t:(real)list) (x:real) =
           (real_of_num:num->real)0) [2]
  proof
    assume (h:real) = (real_of_num:num->real)0 [3];
    !(N:num) (i:num->real).
        (!(x:real).
             (poly:(real)list->real->real) (t:(real)list) (x:real) =
             (real_of_num:num->real)0
             ==> (?(n:num).
                      (n:num) < (N:num) /\
                      (x:real) = (i:num->real) (n:num)))
        ==> ~(!(x:real).
                  (real_mul:real->real->real) (x:real)
                  ((poly:(real)list->real->real) (t:(real)list)
                  (x:real)) =
                  (real_of_num:num->real)0) [4]
    proof
      let N be num;
      let i be num->real;
      assume !(x:real).
                 (poly:(real)list->real->real) (t:(real)list) (x:real) =
                 (real_of_num:num->real)0
                 ==> (?(n:num).
                          (n:num) < (N:num) /\
                          (x:real) = (i:num->real) (n:num)) [5];
      !(a:real).
          (!(x:real).
               (poly:(real)list->real->real) (t:(real)list) (x:real) =
               (real_of_num:num->real)0
               ==> (real_lt:real->real->bool) (x:real) (a:real))
          ==> ~(!(x:real).
                    (real_mul:real->real->real) (x:real)
                    ((poly:(real)list->real->real) (t:(real)list)
                    (x:real)) =
                    (real_of_num:num->real)0) [6]
      proof
        let a be real;
        assume !(x:real).
                   (poly:(real)list->real->real) (t:(real)list)
                   (x:real) =
                   (real_of_num:num->real)0
                   ==> (real_lt:real->real->bool) (x:real) (a:real) [7];
        ~((real_add:real->real->real) ((real_abs:real->real) (a:real))
          ((real_of_num:num->real)1) =
          (real_of_num:num->real)0) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),3,5,7;
        (real_lt:real->real->bool)
        ((real_add:real->real->real) ((real_abs:real->real) (a:real))
        ((real_of_num:num->real)1))
        (a:real)
        ==> (F:bool) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),3,5,7;
        ~((poly:(real)list->real->real) (t:(real)list)
          ((real_add:real->real->real) ((real_abs:real->real) (a:real))
          ((real_of_num:num->real)1)) =
          (real_of_num:num->real)0) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP (ASSUME (parse_term "!x. (poly t x = &0) ==> x < a"))))),3,5,7,9;
        ~((real_add:real->real->real) ((real_abs:real->real) (a:real))
          ((real_of_num:num->real)1) =
          (real_of_num:num->real)0) /\
        ~((poly:(real)list->real->real) (t:(real)list)
          ((real_add:real->real->real) ((real_abs:real->real) (a:real))
          ((real_of_num:num->real)1)) =
          (real_of_num:num->real)0) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,5,7,8,10;
        (real_mul:real->real->real)
        ((real_add:real->real->real) ((real_abs:real->real) (a:real))
        ((real_of_num:num->real)1))
        ((poly:(real)list->real->real) (t:(real)list)
        ((real_add:real->real->real) ((real_abs:real->real) (a:real))
        ((real_of_num:num->real)1))) =
        (real_of_num:num->real)0
        ==> (F:bool) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ENTIRE; DE_MORGAN_THM]),3,5,7,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "abs(a) + &1")))),3,5,7,12;
      (?(a:real).
           !(x:real).
               (poly:(real)list->real->real) (t:(real)list) (x:real) =
               (real_of_num:num->real)0
               ==> (real_lt:real->real->bool) (x:real) (a:real))
      ==> ~(!(x:real).
                (real_mul:real->real->real) (x:real)
                ((poly:(real)list->real->real) (t:(real)list) (x:real)) =
                (real_of_num:num->real)0) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "a:real"))),3,5,6;
      ((!(x:real).
            (\(x:real).
                 (poly:(real)list->real->real) (t:(real)list) (x:real) =
                 (real_of_num:num->real)0)
            (x:real)
            ==> (?(n:num).
                     (n:num) < (N:num) /\
                     (x:real) = (i:num->real) (n:num)))
       ==> (?(a:real).
                !(x:real).
                    (\(x:real).
                         (poly:(real)list->real->real) (t:(real)list)
                         (x:real) =
                         (real_of_num:num->real)0)
                    (x:real)
                    ==> (real_lt:real->real->bool) (x:real) (a:real)))
      ==> ~(!(x:real).
                (real_mul:real->real->real) (x:real)
                ((poly:(real)list->real->real) (t:(real)list) (x:real)) =
                (real_of_num:num->real)0) [14]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [])),3,5,13;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "i:num->real";
     parse_term "N:num";
     parse_term "\\x. poly t x = &0"] FINITE_LEMMA)),3,5,14;
    (?(N:num) (i:num->real).
         !(x:real).
             (poly:(real)list->real->real) (t:(real)list) (x:real) =
             (real_of_num:num->real)0
             ==> (?(n:num).
                      (n:num) < (N:num) /\
                      (x:real) = (i:num->real) (n:num)))
    ==> ~(!(x:real).
              (real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real)) =
              (real_of_num:num->real)0) [15] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "N:num")
     (X_CHOOSE_TAC (parse_term "i:num->real")))),3,4;
    ~(!(x:real).
          (poly:(real)list->real->real) (t:(real)list) (x:real) =
          (real_of_num:num->real)0)
    ==> ~(!(x:real).
              (real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real)) =
              (real_of_num:num->real)0) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let lemma = REWRITE_RULE [FUN_EQ_THM; poly] POLY_ROOTS_FINITE in\nDISCH_THEN ((o) MP_TAC (REWRITE_RULE [lemma]))"),3,15;
    (!(x:real).
         (real_mul:real->real->real) (x:real)
         ((poly:(real)list->real->real) (t:(real)list) (x:real)) =
         (real_of_num:num->real)0)
    ==> (!(x:real).
             (poly:(real)list->real->real) (t:(real)list) (x:real) =
             (real_of_num:num->real)0) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC CONTRAPOS_CONV),3,16;
    (!(x:real).
         (real_add:real->real->real) ((real_of_num:num->real)0)
         ((real_mul:real->real->real) (x:real)
         ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
         (real_of_num:num->real)0)
    ==> (!(x:real).
             (poly:(real)list->real->real) (t:(real)list) (x:real) =
             (real_of_num:num->real)0) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ADD_LID]),3,17;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,18;
  ~((h:real) = (real_of_num:num->real)0)
  ==> (!(x:real).
           (real_add:real->real->real) (h:real)
           ((real_mul:real->real->real) (x:real)
           ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
           (real_of_num:num->real)0)
  ==> (h:real) = (real_of_num:num->real)0 /\
      (!(x:real).
           (poly:(real)list->real->real) (t:(real)list) (x:real) =
           (real_of_num:num->real)0) [19]
  proof
    assume ~((h:real) = (real_of_num:num->real)0) [20];
    ~((h:real) = (real_of_num:num->real)0)
    ==> (real_add:real->real->real) (h:real)
        ((real_mul:real->real->real) ((real_of_num:num->real)0)
        ((poly:(real)list->real->real) (t:(real)list)
        ((real_of_num:num->real)0))) =
        (real_of_num:num->real)0
    ==> (F:bool) [21] from REAL_ARITH_TAC;
    (real_add:real->real->real) (h:real)
    ((real_mul:real->real->real) ((real_of_num:num->real)0)
    ((poly:(real)list->real->real) (t:(real)list)
    ((real_of_num:num->real)0))) =
    (real_of_num:num->real)0
    ==> (F:bool) [22]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),20,21;
    ~(!(x:real).
          (real_add:real->real->real) (h:real)
          ((real_mul:real->real->real) (x:real)
          ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
          (real_of_num:num->real)0) [23]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "&0")))),20,22;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),20,23;
  (!(x:real).
       (real_add:real->real->real) (h:real)
       ((real_mul:real->real->real) (x:real)
       ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
       (real_of_num:num->real)0)
  ==> (h:real) = (real_of_num:num->real)0 /\
      (!(x:real).
           (poly:(real)list->real->real) (t:(real)list) (x:real) =
           (real_of_num:num->real)0) [24]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "h = &0")),2,19;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; poly]),24;
|miz}));;

let POLY_ZERO = Miz3_inline.prove
 (`!p. (poly p = poly []) <=> ALL (\c. c = &0) p`,
  ("@binding:Library/poly.ml:604:4:POLY_ZERO:0", {miz|!(p:(real)list).
    ((poly:(real)list->real->real) (p:(real)list) =
     (poly:(real)list->real->real) []) =
    (ALL:(real->bool)->(real)list->bool)
    (\(c:real). (c:real) = (real_of_num:num->real)0)
    (p:(real)list) [1]
proof
  ((poly:(real)list->real->real) [] = (poly:(real)list->real->real) []) =
  (ALL:(real->bool)->(real)list->bool)
  (\(c:real). (c:real) = (real_of_num:num->real)0)
  [] [2] by ASM_REWRITE_TAC [ALL];
  !(h:real) (t:(real)list).
      ((poly:(real)list->real->real) (t:(real)list) =
       (poly:(real)list->real->real) []) =
      (ALL:(real->bool)->(real)list->bool)
      (\(c:real). (c:real) = (real_of_num:num->real)0)
      (t:(real)list)
      ==> ((poly:(real)list->real->real)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)) =
           (poly:(real)list->real->real) []) =
          (ALL:(real->bool)->(real)list->bool)
          (\(c:real). (c:real) = (real_of_num:num->real)0)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) [3]
  proof
    let h be real;
    let t be (real)list;
    assume ((poly:(real)list->real->real) (t:(real)list) =
            (poly:(real)list->real->real) []) =
           (ALL:(real->bool)->(real)list->bool)
           (\(c:real). (c:real) = (real_of_num:num->real)0)
           (t:(real)list) [4];
    (h:real) = (real_of_num:num->real)0 /\
    (poly:(real)list->real->real) (t:(real)list) =
    (poly:(real)list->real->real) []
    ==> (h:real) = (real_of_num:num->real)0 /\
        (ALL:(real->bool)->(real)list->bool)
        (\(c:real). (c:real) = (real_of_num:num->real)0)
        (t:(real)list) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    (poly:(real)list->real->real)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
    (poly:(real)list->real->real) []
    ==> (h:real) = (real_of_num:num->real)0 /\
        (ALL:(real->bool)->(real)list->bool)
        (\(c:real). (c:real) = (real_of_num:num->real)0)
        (t:(real)list) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP POLY_ZERO_LEMMA))),4,5;
    (poly:(real)list->real->real) (t:(real)list) =
    (poly:(real)list->real->real) []
    ==> (h:real) = (real_of_num:num->real)0
    ==> (poly:(real)list->real->real)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
        (poly:(real)list->real->real) [] [7]
    proof
      assume (poly:(real)list->real->real) (t:(real)list) =
             (poly:(real)list->real->real) [] [8];
      assume (h:real) = (real_of_num:num->real)0 [9];
      !(x:real).
          (real_add:real->real->real) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real)
          ((real_of_num:num->real)0)) =
          (real_of_num:num->real)0 [10]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),9,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [FUN_EQ_THM; poly]),9,8,10;
    (h:real) = (real_of_num:num->real)0 /\
    (poly:(real)list->real->real) (t:(real)list) =
    (poly:(real)list->real->real) []
    ==> (poly:(real)list->real->real)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
        (poly:(real)list->real->real) [] [11]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),7;
    (h:real) = (real_of_num:num->real)0 /\
    (ALL:(real->bool)->(real)list->bool)
    (\(c:real). (c:real) = (real_of_num:num->real)0)
    (t:(real)list)
    ==> (poly:(real)list->real->real)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
        (poly:(real)list->real->real) [] [12]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) SUBST1_TAC SYM)),4,11;
    ((poly:(real)list->real->real)
     ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
     (poly:(real)list->real->real) []) =
    ((h:real) = (real_of_num:num->real)0 /\
     (ALL:(real->bool)->(real)list->bool)
     (\(c:real). (c:real) = (real_of_num:num->real)0)
     (t:(real)list)) [13] by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),4,6,12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ALL]),4,13;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful triviality.                                                        *)
(* ------------------------------------------------------------------------- *)

let POLY_DIFF_AUX_ISZERO = Miz3_inline.prove
 (`!p n. ALL (\c. c = &0) (poly_diff_aux (SUC n) p) <=>
         ALL (\c. c = &0) p`,
  ("@binding:Library/poly.ml:615:4:POLY_DIFF_AUX_ISZERO:0", {miz|!(p:(real)list) (n:num).
    (ALL:(real->bool)->(real)list->bool)
    (\(c:real). (c:real) = (real_of_num:num->real)0)
    ((poly_diff_aux:num->(real)list->(real)list)
     ((SUC:num->num) (n:num))
    (p:(real)list)) =
    (ALL:(real->bool)->(real)list->bool)
    (\(c:real). (c:real) = (real_of_num:num->real)0)
    (p:(real)list) [1]
proof
  !(n:num).
      (ALL:(real->bool)->(real)list->bool)
      (\(c:real). (c:real) = (real_of_num:num->real)0)
      ((poly_diff_aux:num->(real)list->(real)list)
       ((SUC:num->num) (n:num))
      []) =
      (ALL:(real->bool)->(real)list->bool)
      (\(c:real). (c:real) = (real_of_num:num->real)0)
      [] [2]
    by ASM_REWRITE_TAC [ALL; poly_diff_aux; REAL_ENTIRE; REAL_OF_NUM_EQ; NOT_SUC];
  !(h:real) (t:(real)list).
      (!(n:num).
           (ALL:(real->bool)->(real)list->bool)
           (\(c:real). (c:real) = (real_of_num:num->real)0)
           ((poly_diff_aux:num->(real)list->(real)list)
            ((SUC:num->num) (n:num))
           (t:(real)list)) =
           (ALL:(real->bool)->(real)list->bool)
           (\(c:real). (c:real) = (real_of_num:num->real)0)
           (t:(real)list))
      ==> (!(n:num).
               (ALL:(real->bool)->(real)list->bool)
               (\(c:real). (c:real) = (real_of_num:num->real)0)
               ((poly_diff_aux:num->(real)list->(real)list)
                ((SUC:num->num) (n:num))
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))) =
               (ALL:(real->bool)->(real)list->bool)
               (\(c:real). (c:real) = (real_of_num:num->real)0)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(n:num).
               (ALL:(real->bool)->(real)list->bool)
               (\(c:real). (c:real) = (real_of_num:num->real)0)
               ((poly_diff_aux:num->(real)list->(real)list)
                ((SUC:num->num) (n:num))
               (t:(real)list)) =
               (ALL:(real->bool)->(real)list->bool)
               (\(c:real). (c:real) = (real_of_num:num->real)0)
               (t:(real)list) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL; poly_diff_aux; REAL_ENTIRE; REAL_OF_NUM_EQ; NOT_SUC]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let POLY_DIFF_ISZERO = Miz3_inline.prove
 (`!p. (poly (diff p) = poly []) ==> ?h. poly p = poly [h]`,
  ("@binding:Library/poly.ml:621:4:POLY_DIFF_ISZERO:0", {miz|!(p:(real)list).
    (poly:(real)list->real->real)
    ((poly_diff:(real)list->(real)list) (p:(real)list)) =
    (poly:(real)list->real->real) []
    ==> (?(h:real).
             (poly:(real)list->real->real) (p:(real)list) =
             (poly:(real)list->real->real) [(h:real)]) [1]
proof
  !(x:real).
      (real_of_num:num->real)0 =
      (real_add:real->real->real) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)0)) [2]
    by REAL_ARITH_TAC;
  (poly:(real)list->real->real) [] =
  (poly:(real)list->real->real) [(real_of_num:num->real)0] [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; poly]),2;
  ?(h:real).
      (poly:(real)list->real->real) [] =
      (poly:(real)list->real->real) [(h:real)] [4]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "&0")),3;
  (ALL:(real->bool)->(real)list->bool)
  (\(c:real). (c:real) = (real_of_num:num->real)0)
  ((poly_diff:(real)list->(real)list) [])
  ==> (?(h:real).
           (poly:(real)list->real->real) [] =
           (poly:(real)list->real->real) [(h:real)]) [5]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [POLY_DIFF_CLAUSES; ALL]),4;
  !(h:real) (t:(real)list).
      ((ALL:(real->bool)->(real)list->bool)
       (\(c:real). (c:real) = (real_of_num:num->real)0)
       ((poly_diff:(real)list->(real)list) (t:(real)list))
       ==> (?(h:real).
                (poly:(real)list->real->real) (t:(real)list) =
                (poly:(real)list->real->real) [(h:real)]))
      ==> (ALL:(real->bool)->(real)list->bool)
          (\(c:real). (c:real) = (real_of_num:num->real)0)
          ((poly_diff:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
      ==> (?(h':real).
               (poly:(real)list->real->real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)) =
               (poly:(real)list->real->real) [(h':real)]) [6]
  proof
    let h be real;
    let t be (real)list;
    assume (ALL:(real->bool)->(real)list->bool)
           (\(c:real). (c:real) = (real_of_num:num->real)0)
           ((poly_diff:(real)list->(real)list) (t:(real)list))
           ==> (?(h:real).
                    (poly:(real)list->real->real) (t:(real)list) =
                    (poly:(real)list->real->real) [(h:real)]) [7];
    (poly:(real)list->real->real) (t:(real)list) =
    (poly:(real)list->real->real) []
    ==> (?(h':real).
             (poly:(real)list->real->real)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)) =
             (poly:(real)list->real->real) [(h':real)]) [8]
    proof
      assume (poly:(real)list->real->real) (t:(real)list) =
             (poly:(real)list->real->real) [] [9];
      (poly:(real)list->real->real)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
      (poly:(real)list->real->real) [(h:real)] [10]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [poly; FUN_EQ_THM]),7,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "h:real")),7,9,10;
    (ALL:(real->bool)->(real)list->bool)
    (\(c:real). (c:real) = (real_of_num:num->real)0)
    (t:(real)list)
    ==> (?(h':real).
             (poly:(real)list->real->real)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)) =
             (poly:(real)list->real->real) [(h':real)]) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM POLY_ZERO]),7,8;
    (ALL:(real->bool)->(real)list->bool)
    (\(c:real). (c:real) = (real_of_num:num->real)0)
    ((poly_diff_aux:num->(real)list->(real)list) 1 (t:(real)list))
    ==> (?(h':real).
             (poly:(real)list->real->real)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)) =
             (poly:(real)list->real->real) [(h':real)]) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [num_CONV (parse_term "1"); POLY_DIFF_AUX_ISZERO]),7,11;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [POLY_DIFF_CLAUSES; ALL]),7,12;
  !(p:(real)list).
      (ALL:(real->bool)->(real)list->bool)
      (\(c:real). (c:real) = (real_of_num:num->real)0)
      ((poly_diff:(real)list->(real)list) (p:(real)list))
      ==> (?(h:real).
               (poly:(real)list->real->real) (p:(real)list) =
               (poly:(real)list->real->real) [(h:real)]) [13]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [POLY_ZERO]),13;
|miz}));;

let POLY_DIFF_ZERO = Miz3_inline.prove
 (`!p. (poly p = poly []) ==> (poly (diff p) = poly [])`,
  ("@binding:Library/poly.ml:630:4:POLY_DIFF_ZERO:0", {miz|!(p:(real)list).
    (poly:(real)list->real->real) (p:(real)list) =
    (poly:(real)list->real->real) []
    ==> (poly:(real)list->real->real)
        ((poly_diff:(real)list->(real)list) (p:(real)list)) =
        (poly:(real)list->real->real) [] [1]
proof
  (ALL:(real->bool)->(real)list->bool)
  (\(c:real). (c:real) = (real_of_num:num->real)0)
  []
  ==> (ALL:(real->bool)->(real)list->bool)
      (\(c:real). (c:real) = (real_of_num:num->real)0)
      ((poly_diff:(real)list->(real)list) []) [2]
    by REWRITE_TAC [poly_diff; NOT_CONS_NIL];
  !(h:real) (t:(real)list).
      ((ALL:(real->bool)->(real)list->bool)
       (\(c:real). (c:real) = (real_of_num:num->real)0)
       (t:(real)list)
       ==> (ALL:(real->bool)->(real)list->bool)
           (\(c:real). (c:real) = (real_of_num:num->real)0)
           ((poly_diff:(real)list->(real)list) (t:(real)list)))
      ==> (ALL:(real->bool)->(real)list->bool)
          (\(c:real). (c:real) = (real_of_num:num->real)0)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
      ==> (ALL:(real->bool)->(real)list->bool)
          (\(c:real). (c:real) = (real_of_num:num->real)0)
          ((poly_diff:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume (ALL:(real->bool)->(real)list->bool)
           (\(c:real). (c:real) = (real_of_num:num->real)0)
           (t:(real)list)
           ==> (ALL:(real->bool)->(real)list->bool)
               (\(c:real). (c:real) = (real_of_num:num->real)0)
               ((poly_diff:(real)list->(real)list) (t:(real)list)) [4];
    (h:real) = (real_of_num:num->real)0
    ==> (ALL:(real->bool)->(real)list->bool)
        (\(c:real). (c:real) = (real_of_num:num->real)0)
        (t:(real)list)
    ==> (ALL:(real->bool)->(real)list->bool)
        (\(c:real). (c:real) = (real_of_num:num->real)0)
        ((poly_diff_aux:num->(real)list->(real)list) 1 (t:(real)list)) [5]
    proof
      assume (h:real) = (real_of_num:num->real)0 [6];
      !(n:num).
          (ALL:(real->bool)->(real)list->bool)
          (\(c:real). (c:real) = (real_of_num:num->real)0)
          []
          ==> (ALL:(real->bool)->(real)list->bool)
              (\(c:real). (c:real) = (real_of_num:num->real)0)
              ((poly_diff_aux:num->(real)list->(real)list) (n:num) []) [7]
        from REWRITE_TAC [ALL; poly_diff_aux];
      !(h:real) (t:(real)list).
          (!(n:num).
               (ALL:(real->bool)->(real)list->bool)
               (\(c:real). (c:real) = (real_of_num:num->real)0)
               (t:(real)list)
               ==> (ALL:(real->bool)->(real)list->bool)
                   (\(c:real). (c:real) = (real_of_num:num->real)0)
                   ((poly_diff_aux:num->(real)list->(real)list) (n:num)
                   (t:(real)list)))
          ==> (!(n:num).
                   (ALL:(real->bool)->(real)list->bool)
                   (\(c:real). (c:real) = (real_of_num:num->real)0)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list))
                   ==> (ALL:(real->bool)->(real)list->bool)
                       (\(c:real). (c:real) = (real_of_num:num->real)0)
                       ((poly_diff_aux:num->(real)list->(real)list)
                        (n:num)
                       ((CONS:real->(real)list->(real)list) (h:real)
                       (t:(real)list)))) [8]
      proof
        let h be real;
        let t be (real)list;
        assume !(n:num).
                   (ALL:(real->bool)->(real)list->bool)
                   (\(c:real). (c:real) = (real_of_num:num->real)0)
                   (t:(real)list)
                   ==> (ALL:(real->bool)->(real)list->bool)
                       (\(c:real). (c:real) = (real_of_num:num->real)0)
                       ((poly_diff_aux:num->(real)list->(real)list)
                        (n:num)
                       (t:(real)list)) [9];
        !(n:num).
            (ALL:(real->bool)->(real)list->bool)
            (\(c:real). (c:real) = (real_of_num:num->real)0)
            (t:(real)list)
            ==> (h:real) = (real_of_num:num->real)0
            ==> (real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
                (h:real) =
                (real_of_num:num->real)0 [10]
        proof
          let n be num;
          assume (ALL:(real->bool)->(real)list->bool)
                 (\(c:real). (c:real) = (real_of_num:num->real)0)
                 (t:(real)list) [11];
          assume (h:real) = (real_of_num:num->real)0 [12];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [REAL_MUL_RZERO]),9,12,11;
        !(n:num).
            (ALL:(real->bool)->(real)list->bool)
            (\(c:real). (c:real) = (real_of_num:num->real)0)
            (t:(real)list)
            ==> (h:real) = (real_of_num:num->real)0
            ==> (ALL:(real->bool)->(real)list->bool)
                (\(c:real). (c:real) = (real_of_num:num->real)0)
                ((poly_diff_aux:num->(real)list->(real)list)
                 ((SUC:num->num) (n:num))
                (t:(real)list)) [13]
        proof
          let n be num;
          assume (ALL:(real->bool)->(real)list->bool)
                 (\(c:real). (c:real) = (real_of_num:num->real)0)
                 (t:(real)list) [14];
          assume (h:real) = (real_of_num:num->real)0 [15];
          (ALL:(real->bool)->(real)list->bool)
          (\(c:real). (c:real) = (real_of_num:num->real)0)
          ((poly_diff_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list)) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),9,15,14,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_RZERO]),9,15,14,16;
        !(n:num).
            (h:real) = (real_of_num:num->real)0 /\
            (ALL:(real->bool)->(real)list->bool)
            (\(c:real). (c:real) = (real_of_num:num->real)0)
            (t:(real)list)
            ==> (real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
                (h:real) =
                (real_of_num:num->real)0 /\
                (ALL:(real->bool)->(real)list->bool)
                (\(c:real). (c:real) = (real_of_num:num->real)0)
                ((poly_diff_aux:num->(real)list->(real)list)
                 ((SUC:num->num) (n:num))
                (t:(real)list)) [17]
          by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),9,10,13;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; poly_diff_aux]),9,17;
      !(t:(real)list) (n:num).
          (ALL:(real->bool)->(real)list->bool)
          (\(c:real). (c:real) = (real_of_num:num->real)0)
          (t:(real)list)
          ==> (ALL:(real->bool)->(real)list->bool)
              (\(c:real). (c:real) = (real_of_num:num->real)0)
              ((poly_diff_aux:num->(real)list->(real)list) (n:num)
              (t:(real)list)) [18]
        by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),7,8;
      !(n:num).
          (ALL:(real->bool)->(real)list->bool)
          (\(c:real). (c:real) = (real_of_num:num->real)0)
          (t:(real)list)
          ==> (ALL:(real->bool)->(real)list->bool)
              (\(c:real). (c:real) = (real_of_num:num->real)0)
              ((poly_diff_aux:num->(real)list->(real)list) (n:num)
              (t:(real)list)) [19]
        by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "t:real list"), (parse_term "t:real list"))),18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "1"), (parse_term "n:num"))),4,6,19;
    (h:real) = (real_of_num:num->real)0 /\
    (ALL:(real->bool)->(real)list->bool)
    (\(c:real). (c:real) = (real_of_num:num->real)0)
    (t:(real)list)
    ==> (ALL:(real->bool)->(real)list->bool)
        (\(c:real). (c:real) = (real_of_num:num->real)0)
        ((poly_diff_aux:num->(real)list->(real)list) 1 (t:(real)list)) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,5;
    (ALL:(real->bool)->(real)list->bool)
    (\(c:real). (c:real) = (real_of_num:num->real)0)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
    ==> (ALL:(real->bool)->(real)list->bool)
        (\(c:real). (c:real) = (real_of_num:num->real)0)
        ((poly_diff_aux:num->(real)list->(real)list) 1
        ((TL:(real)list->(real)list)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))) [21]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; TL]),4,20;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly_diff; NOT_CONS_NIL]),4,21;
  !(p:(real)list).
      (ALL:(real->bool)->(real)list->bool)
      (\(c:real). (c:real) = (real_of_num:num->real)0)
      (p:(real)list)
      ==> (ALL:(real->bool)->(real)list->bool)
          (\(c:real). (c:real) = (real_of_num:num->real)0)
          ((poly_diff:(real)list->(real)list) (p:(real)list)) [22]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [POLY_ZERO]),22;
|miz}));;

let POLY_DIFF_WELLDEF = Miz3_inline.prove
 (`!p q. (poly p = poly q) ==> (poly (diff p) = poly (diff q))`,
  ("@binding:Library/poly.ml:642:4:POLY_DIFF_WELLDEF:0", {miz|!(p:(real)list) (q:(real)list).
    (poly:(real)list->real->real) (p:(real)list) =
    (poly:(real)list->real->real) (q:(real)list)
    ==> (poly:(real)list->real->real)
        ((poly_diff:(real)list->(real)list) (p:(real)list)) =
        (poly:(real)list->real->real)
        ((poly_diff:(real)list->(real)list) (q:(real)list)) [1]
proof
  let p q be (real)list;
  assume (poly:(real)list->real->real) (p:(real)list) =
         (poly:(real)list->real->real) (q:(real)list) [2];
  (!(x:real).
       (real_add:real->real->real)
       ((poly:(real)list->real->real)
        ((poly_diff:(real)list->(real)list) (p:(real)list))
       (x:real))
       ((real_neg:real->real)
       ((poly:(real)list->real->real)
        ((poly_diff:(real)list->(real)list) (q:(real)list))
       (x:real))) =
       (real_of_num:num->real)0)
  ==> (!(x:real).
           (poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
           (x:real) =
           (poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (q:(real)list))
           (x:real)) [3]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [REAL_ARITH (parse_term "(a + --b = &0) <=> (a = b)")]),2;
  ((!(x:real).
        (real_add:real->real->real)
        ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((poly:(real)list->real->real)
         ((poly_neg:(real)list->(real)list) (q:(real)list))
        (x:real)) =
        (poly:(real)list->real->real) [] (x:real))
   ==> (!(x:real).
            (real_add:real->real->real)
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x:real))
            ((poly:(real)list->real->real)
             ((poly_neg:(real)list->(real)list)
             ((poly_diff:(real)list->(real)list) (q:(real)list)))
            (x:real)) =
            (poly:(real)list->real->real) [] (x:real)))
  ==> (!(x:real).
           (poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
           (x:real) =
           (poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (q:(real)list))
           (x:real)) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [POLY_NEG; poly; REAL_ARITH (parse_term "a + --a = &0")]),2,3;
  ((poly:(real)list->real->real)
   ((poly_add:(real)list->(real)list->(real)list) (p:(real)list)
   ((poly_neg:(real)list->(real)list) (q:(real)list))) =
   (poly:(real)list->real->real) []
   ==> (poly:(real)list->real->real)
       ((poly_diff:(real)list->(real)list)
       ((poly_add:(real)list->(real)list->(real)list) (p:(real)list)
       ((poly_neg:(real)list->(real)list) (q:(real)list)))) =
       (poly:(real)list->real->real) [])
  ==> (poly:(real)list->real->real)
      ((poly_diff:(real)list->(real)list) (p:(real)list)) =
      (poly:(real)list->real->real)
      ((poly_diff:(real)list->(real)list) (q:(real)list)) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_DIFF_ADD; POLY_DIFF_NEG; POLY_ADD]),2,4;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "p ++ neg(q)") POLY_DIFF_ZERO)),2,5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basics of divisibility.                                                   *)
(* ------------------------------------------------------------------------- *)

let divides = new_definition
  `p1 divides p2 <=> ?q. poly p2 = poly (p1 ** q)`;;

let POLY_PRIMES = Miz3_inline.prove
 (`!a p q. [a; &1] divides (p ** q) <=>
          [a; &1] divides p \/ [a; &1] divides q`,
  ("@binding:Library/poly.ml:656:4:POLY_PRIMES:0", {miz|!(a:real) (p:(real)list) (q:(real)list).
    (poly_divides:(real)list->(real)list->bool)
    [(a:real); (real_of_num:num->real)1]
    ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
    (q:(real)list)) =
    ((poly_divides:(real)list->(real)list->bool)
     [(a:real); (real_of_num:num->real)1]
     (p:(real)list) \/
     (poly_divides:(real)list->(real)list->bool)
     [(a:real); (real_of_num:num->real)1]
     (q:(real)list)) [1]
proof
  !(p:(real)list) (q:(real)list) (a:real).
      (poly_divides:(real)list->(real)list->bool)
      [(a:real); (real_of_num:num->real)1]
      ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
      (q:(real)list)) =
      ((poly_divides:(real)list->(real)list->bool)
       [(a:real); (real_of_num:num->real)1]
       (p:(real)list) \/
       (poly_divides:(real)list->(real)list->bool)
       [(a:real); (real_of_num:num->real)1]
       (q:(real)list)) [2]
  proof
    let p q be (real)list;
    let a be real;
    !(r:(real)list).
        (real_mul:real->real->real)
        ((poly:(real)list->real->real) (p:(real)list)
        ((real_neg:real->real) (a:real)))
        ((poly:(real)list->real->real) (q:(real)list)
        ((real_neg:real->real) (a:real))) =
        (real_mul:real->real->real)
        ((real_add:real->real->real) (a:real)
        ((real_neg:real->real) (a:real)))
        ((poly:(real)list->real->real) (r:(real)list)
        ((real_neg:real->real) (a:real)))
        ==> (?(q:(real)list).
                 !(x:real).
                     (poly:(real)list->real->real) (p:(real)list)
                     (x:real) =
                     (real_mul:real->real->real)
                     ((real_add:real->real->real) (a:real) (x:real))
                     ((poly:(real)list->real->real) (q:(real)list)
                     (x:real))) \/
            (?(q':(real)list).
                 !(x:real).
                     (poly:(real)list->real->real) (q:(real)list)
                     (x:real) =
                     (real_mul:real->real->real)
                     ((real_add:real->real->real) (a:real) (x:real))
                     ((poly:(real)list->real->real) (q':(real)list)
                     (x:real))) [3]
    proof
      let r be (real)list;
      (poly:(real)list->real->real) (p:(real)list)
      ((real_neg:real->real) (a:real)) =
      (real_of_num:num->real)0
      ==> (?(q:(real)list).
               !(x:real).
                   (poly:(real)list->real->real) (p:(real)list)
                   (x:real) =
                   (real_mul:real->real->real)
                   ((real_add:real->real->real) (a:real) (x:real))
                   ((poly:(real)list->real->real) (q:(real)list)
                   (x:real))) \/
          (?(q':(real)list).
               !(x:real).
                   (poly:(real)list->real->real) (q:(real)list)
                   (x:real) =
                   (real_mul:real->real->real)
                   ((real_add:real->real->real) (a:real) (x:real))
                   ((poly:(real)list->real->real) (q':(real)list)
                   (x:real))) [4]
      proof
        assume (poly:(real)list->real->real) (p:(real)list)
               ((real_neg:real->real) (a:real)) =
               (real_of_num:num->real)0 [5];
        ?(q:(real)list).
            !(x:real).
                (poly:(real)list->real->real) (p:(real)list) (x:real) =
                (real_mul:real->real->real)
                ((real_add:real->real->real) (a:real) (x:real))
                ((poly:(real)list->real->real) (q:(real)list) (x:real)) [6] by MIZ3_HOL_CONTEXT [""] (thenl_
  (then_
     (then_ (POP_ASSUM ((o) MP_TAC (REWRITE_RULE [POLY_LINEAR_DIVIDES])))
        (REWRITE_TAC [REAL_NEG_NEG]))
     (DISCH_THEN
        (DISJ_CASES_THEN2 SUBST_ALL_TAC
           (X_CHOOSE_THEN (parse_term "s:real list") SUBST_ALL_TAC))))
  [then_ (EXISTS_TAC (parse_term "[]:real list"))
     (REWRITE_TAC [poly; REAL_MUL_RZERO]);
  then_
    (then_ (then_ (EXISTS_TAC (parse_term "s:real list")) GEN_TAC)
       (REWRITE_TAC [POLY_MUL; poly])) REAL_ARITH_TAC]),5;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISJ1_TAC),5,6;
      (poly:(real)list->real->real) (q:(real)list)
      ((real_neg:real->real) (a:real)) =
      (real_of_num:num->real)0
      ==> (?(q:(real)list).
               !(x:real).
                   (poly:(real)list->real->real) (p:(real)list)
                   (x:real) =
                   (real_mul:real->real->real)
                   ((real_add:real->real->real) (a:real) (x:real))
                   ((poly:(real)list->real->real) (q:(real)list)
                   (x:real))) \/
          (?(q':(real)list).
               !(x:real).
                   (poly:(real)list->real->real) (q:(real)list)
                   (x:real) =
                   (real_mul:real->real->real)
                   ((real_add:real->real->real) (a:real) (x:real))
                   ((poly:(real)list->real->real) (q':(real)list)
                   (x:real))) [7]
      proof
        assume (poly:(real)list->real->real) (q:(real)list)
               ((real_neg:real->real) (a:real)) =
               (real_of_num:num->real)0 [8];
        ?(q':(real)list).
            !(x:real).
                (poly:(real)list->real->real) (q:(real)list) (x:real) =
                (real_mul:real->real->real)
                ((real_add:real->real->real) (a:real) (x:real))
                ((poly:(real)list->real->real) (q':(real)list)
                (x:real)) [9] by MIZ3_HOL_CONTEXT [""] (thenl_
  (then_
     (then_ (POP_ASSUM ((o) MP_TAC (REWRITE_RULE [POLY_LINEAR_DIVIDES])))
        (REWRITE_TAC [REAL_NEG_NEG]))
     (DISCH_THEN
        (DISJ_CASES_THEN2 SUBST_ALL_TAC
           (X_CHOOSE_THEN (parse_term "s:real list") SUBST_ALL_TAC))))
  [then_ (EXISTS_TAC (parse_term "[]:real list"))
     (REWRITE_TAC [poly; REAL_MUL_RZERO]);
  then_
    (then_ (then_ (EXISTS_TAC (parse_term "s:real list")) GEN_TAC)
       (REWRITE_TAC [POLY_MUL; poly])) REAL_ARITH_TAC]),8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISJ2_TAC),8,9;
      (poly:(real)list->real->real) (p:(real)list)
      ((real_neg:real->real) (a:real)) =
      (real_of_num:num->real)0 \/
      (poly:(real)list->real->real) (q:(real)list)
      ((real_neg:real->real) (a:real)) =
      (real_of_num:num->real)0
      ==> (?(q:(real)list).
               !(x:real).
                   (poly:(real)list->real->real) (p:(real)list)
                   (x:real) =
                   (real_mul:real->real->real)
                   ((real_add:real->real->real) (a:real) (x:real))
                   ((poly:(real)list->real->real) (q:(real)list)
                   (x:real))) \/
          (?(q':(real)list).
               !(x:real).
                   (poly:(real)list->real->real) (q:(real)list)
                   (x:real) =
                   (real_mul:real->real->real)
                   ((real_add:real->real->real) (a:real) (x:real))
                   ((poly:(real)list->real->real) (q':(real)list)
                   (x:real))) [10]
        by MIZ3_HOL_BRANCHES [] 2 (DISCH_THEN DISJ_CASES_TAC),4,7;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ENTIRE; GSYM real_sub; REAL_SUB_REFL; REAL_MUL_LZERO]),10;
    (?(q':(real)list).
         !(x:real).
             (real_mul:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (x:real))
             ((poly:(real)list->real->real) (q:(real)list) (x:real)) =
             (real_mul:real->real->real)
             ((real_add:real->real->real) (a:real) (x:real))
             ((poly:(real)list->real->real) (q':(real)list) (x:real)))
    ==> (?(q:(real)list).
             !(x:real).
                 (poly:(real)list->real->real) (p:(real)list) (x:real) =
                 (real_mul:real->real->real)
                 ((real_add:real->real->real) (a:real) (x:real))
                 ((poly:(real)list->real->real) (q:(real)list)
                 (x:real))) \/
        (?(q':(real)list).
             !(x:real).
                 (poly:(real)list->real->real) (q:(real)list) (x:real) =
                 (real_mul:real->real->real)
                 ((real_add:real->real->real) (a:real) (x:real))
                 ((poly:(real)list->real->real) (q':(real)list)
                 (x:real))) [11] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "r:real list")
     ((o) MP_TAC (SPEC (parse_term "--a"))))),3;
    !(s:(real)list).
        (!(x:real).
             (poly:(real)list->real->real) (p:(real)list) (x:real) =
             (real_mul:real->real->real)
             ((real_add:real->real->real) (a:real) (x:real))
             ((poly:(real)list->real->real) (s:(real)list) (x:real)))
        ==> (?(q':(real)list).
                 !(x:real).
                     (real_mul:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (x:real))
                     ((poly:(real)list->real->real) (q:(real)list)
                     (x:real)) =
                     (real_mul:real->real->real)
                     ((real_add:real->real->real) (a:real) (x:real))
                     ((poly:(real)list->real->real) (q':(real)list)
                     (x:real))) [12]
    proof
      let s be (real)list;
      assume !(x:real).
                 (poly:(real)list->real->real) (p:(real)list) (x:real) =
                 (real_mul:real->real->real)
                 ((real_add:real->real->real) (a:real) (x:real))
                 ((poly:(real)list->real->real) (s:(real)list)
                 (x:real)) [13];
      !(x:real).
          (real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_add:real->real->real) (a:real) (x:real))
          ((poly:(real)list->real->real) (s:(real)list) (x:real)))
          ((poly:(real)list->real->real) (q:(real)list) (x:real)) =
          (real_mul:real->real->real)
          ((real_add:real->real->real) (a:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_mul:(real)list->(real)list->(real)list)
            (s:(real)list)
           (q:(real)list))
          (x:real)) [14]
      proof
        let x be real;
        (real_mul:real->real->real)
        ((real_mul:real->real->real)
         ((real_add:real->real->real) (a:real) (x:real))
        ((poly:(real)list->real->real) (s:(real)list) (x:real)))
        ((poly:(real)list->real->real) (q:(real)list) (x:real)) =
        (real_mul:real->real->real)
        ((real_add:real->real->real) (a:real) (x:real))
        ((real_mul:real->real->real)
         ((poly:(real)list->real->real) (s:(real)list) (x:real))
        ((poly:(real)list->real->real) (q:(real)list) (x:real))) [15]
          by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),13;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [POLY_MUL]),13,15;
      ?(q':(real)list).
          !(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real)
               ((real_add:real->real->real) (a:real) (x:real))
              ((poly:(real)list->real->real) (s:(real)list) (x:real)))
              ((poly:(real)list->real->real) (q:(real)list) (x:real)) =
              (real_mul:real->real->real)
              ((real_add:real->real->real) (a:real) (x:real))
              ((poly:(real)list->real->real) (q':(real)list) (x:real)) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "s ** q")),13,14;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),13,16;
    !(s:(real)list).
        (!(x:real).
             (poly:(real)list->real->real) (q:(real)list) (x:real) =
             (real_mul:real->real->real)
             ((real_add:real->real->real) (a:real) (x:real))
             ((poly:(real)list->real->real) (s:(real)list) (x:real)))
        ==> (?(q':(real)list).
                 !(x:real).
                     (real_mul:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (x:real))
                     ((poly:(real)list->real->real) (q:(real)list)
                     (x:real)) =
                     (real_mul:real->real->real)
                     ((real_add:real->real->real) (a:real) (x:real))
                     ((poly:(real)list->real->real) (q':(real)list)
                     (x:real))) [17]
    proof
      let s be (real)list;
      assume !(x:real).
                 (poly:(real)list->real->real) (q:(real)list) (x:real) =
                 (real_mul:real->real->real)
                 ((real_add:real->real->real) (a:real) (x:real))
                 ((poly:(real)list->real->real) (s:(real)list)
                 (x:real)) [18];
      !(x:real).
          (real_mul:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (x:real))
          ((real_mul:real->real->real)
           ((real_add:real->real->real) (a:real) (x:real))
          ((poly:(real)list->real->real) (s:(real)list) (x:real))) =
          (real_mul:real->real->real)
          ((real_add:real->real->real) (a:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_mul:(real)list->(real)list->(real)list)
            (p:(real)list)
           (s:(real)list))
          (x:real)) [19]
      proof
        let x be real;
        (real_mul:real->real->real)
        ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((real_mul:real->real->real)
         ((real_add:real->real->real) (a:real) (x:real))
        ((poly:(real)list->real->real) (s:(real)list) (x:real))) =
        (real_mul:real->real->real)
        ((real_add:real->real->real) (a:real) (x:real))
        ((real_mul:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((poly:(real)list->real->real) (s:(real)list) (x:real))) [20]
          by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),18;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [POLY_MUL]),18,20;
      ?(q':(real)list).
          !(x:real).
              (real_mul:real->real->real)
              ((poly:(real)list->real->real) (p:(real)list) (x:real))
              ((real_mul:real->real->real)
               ((real_add:real->real->real) (a:real) (x:real))
              ((poly:(real)list->real->real) (s:(real)list) (x:real))) =
              (real_mul:real->real->real)
              ((real_add:real->real->real) (a:real) (x:real))
              ((poly:(real)list->real->real) (q':(real)list) (x:real)) [21]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "p ** s")),18,19;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),18,21;
    (?(q:(real)list).
         !(x:real).
             (poly:(real)list->real->real) (p:(real)list) (x:real) =
             (real_mul:real->real->real)
             ((real_add:real->real->real) (a:real) (x:real))
             ((poly:(real)list->real->real) (q:(real)list) (x:real))) \/
    (?(q':(real)list).
         !(x:real).
             (poly:(real)list->real->real) (q:(real)list) (x:real) =
             (real_mul:real->real->real)
             ((real_add:real->real->real) (a:real) (x:real))
             ((poly:(real)list->real->real) (q':(real)list) (x:real)))
    ==> (?(q':(real)list).
             !(x:real).
                 (real_mul:real->real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (x:real))
                 ((poly:(real)list->real->real) (q:(real)list)
                 (x:real)) =
                 (real_mul:real->real->real)
                 ((real_add:real->real->real) (a:real) (x:real))
                 ((poly:(real)list->real->real) (q':(real)list)
                 (x:real))) [22]
      by MIZ3_HOL_BRANCHES [] 2 (DISCH_THEN (DISJ_CASES_THEN (X_CHOOSE_TAC (parse_term "s:real list")))),12,17;
    (?(q':(real)list).
         !(x:real).
             (real_mul:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (x:real))
             ((poly:(real)list->real->real) (q:(real)list) (x:real)) =
             (real_mul:real->real->real)
             ((real_add:real->real->real) (a:real) (x:real))
             ((poly:(real)list->real->real) (q':(real)list) (x:real))) =
    ((?(q:(real)list).
          !(x:real).
              (poly:(real)list->real->real) (p:(real)list) (x:real) =
              (real_mul:real->real->real)
              ((real_add:real->real->real) (a:real) (x:real))
              ((poly:(real)list->real->real) (q:(real)list) (x:real))) \/
     (?(q':(real)list).
          !(x:real).
              (poly:(real)list->real->real) (q:(real)list) (x:real) =
              (real_mul:real->real->real)
              ((real_add:real->real->real) (a:real) (x:real))
              ((poly:(real)list->real->real) (q':(real)list) (x:real)))) [23]
      by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),11,22;
    (?(q':(real)list).
         !(x:real).
             (real_mul:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (x:real))
             ((poly:(real)list->real->real) (q:(real)list) (x:real)) =
             (real_mul:real->real->real)
             ((real_add:real->real->real) (a:real)
             ((real_mul:real->real->real) (x:real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_mul:real->real->real) (x:real)
             ((real_of_num:num->real)0)))))
             ((poly:(real)list->real->real) (q':(real)list) (x:real))) =
    ((?(q:(real)list).
          !(x:real).
              (poly:(real)list->real->real) (p:(real)list) (x:real) =
              (real_mul:real->real->real)
              ((real_add:real->real->real) (a:real)
              ((real_mul:real->real->real) (x:real)
              ((real_add:real->real->real) ((real_of_num:num->real)1)
              ((real_mul:real->real->real) (x:real)
              ((real_of_num:num->real)0)))))
              ((poly:(real)list->real->real) (q:(real)list) (x:real))) \/
     (?(q':(real)list).
          !(x:real).
              (poly:(real)list->real->real) (q:(real)list) (x:real) =
              (real_mul:real->real->real)
              ((real_add:real->real->real) (a:real)
              ((real_mul:real->real->real) (x:real)
              ((real_add:real->real->real) ((real_of_num:num->real)1)
              ((real_mul:real->real->real) (x:real)
              ((real_of_num:num->real)0)))))
              ((poly:(real)list->real->real) (q':(real)list) (x:real)))) [24]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_RZERO; REAL_ADD_RID; REAL_MUL_RID]),23;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides; POLY_MUL; FUN_EQ_THM; poly]),24;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let POLY_DIVIDES_REFL = Miz3_inline.prove
 (`!p. p divides p`,
  ("@binding:Library/poly.ml:676:4:POLY_DIVIDES_REFL:0", {miz|!(p:(real)list).
    (poly_divides:(real)list->(real)list->bool) (p:(real)list)
    (p:(real)list) [1]
proof
  let p be (real)list;
  !(x:real).
      (poly:(real)list->real->real) (p:(real)list) (x:real) =
      (real_mul:real->real->real)
      ((poly:(real)list->real->real) (p:(real)list) (x:real))
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)0))) [2]
    by REAL_ARITH_TAC;
  (poly:(real)list->real->real) (p:(real)list) =
  (poly:(real)list->real->real)
  ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
  [(real_of_num:num->real)1]) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; poly]),2;
  ?(q:(real)list).
      (poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real)
      ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
      (q:(real)list)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "[&1]")),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides]),4;
|miz}));;

let POLY_DIVIDES_TRANS = Miz3_inline.prove
 (`!p q r. p divides q /\ q divides r ==> p divides r`,
  ("@binding:Library/poly.ml:681:4:POLY_DIVIDES_TRANS:0", {miz|!(p:(real)list) (q:(real)list) (r:(real)list).
    (poly_divides:(real)list->(real)list->bool) (p:(real)list)
    (q:(real)list) /\
    (poly_divides:(real)list->(real)list->bool) (q:(real)list)
    (r:(real)list)
    ==> (poly_divides:(real)list->(real)list->bool) (p:(real)list)
        (r:(real)list) [1]
proof
  !(q:(real)list) (p:(real)list) (r:(real)list).
      (poly_divides:(real)list->(real)list->bool) (p:(real)list)
      (q:(real)list) /\
      (poly_divides:(real)list->(real)list->bool) (q:(real)list)
      (r:(real)list)
      ==> (poly_divides:(real)list->(real)list->bool) (p:(real)list)
          (r:(real)list) [2]
  proof
    let q p r be (real)list;
    !(s:(real)list).
        (poly:(real)list->real->real) (r:(real)list) =
        (poly:(real)list->real->real)
        ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
        (s:(real)list))
        ==> (?(q':(real)list).
                 (poly:(real)list->real->real) (q:(real)list) =
                 (poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  (p:(real)list)
                 (q':(real)list)))
        ==> (?(q:(real)list).
                 (poly:(real)list->real->real) (r:(real)list) =
                 (poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  (p:(real)list)
                 (q:(real)list))) [3]
    proof
      let s be (real)list;
      assume (poly:(real)list->real->real) (r:(real)list) =
             (poly:(real)list->real->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              (q:(real)list)
             (s:(real)list)) [4];
      !(t:(real)list).
          (poly:(real)list->real->real) (q:(real)list) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
          (t:(real)list))
          ==> (?(q:(real)list).
                   (poly:(real)list->real->real) (r:(real)list) =
                   (poly:(real)list->real->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    (p:(real)list)
                   (q:(real)list))) [5]
      proof
        let t be (real)list;
        assume (poly:(real)list->real->real) (q:(real)list) =
               (poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                (p:(real)list)
               (t:(real)list)) [6];
        (poly:(real)list->real->real) (r:(real)list) =
        (poly:(real)list->real->real)
        ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
        ((poly_mul:(real)list->(real)list->(real)list) (t:(real)list)
        (s:(real)list))) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [FUN_EQ_THM; POLY_MUL; REAL_MUL_ASSOC]),4,6;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "t ** s")),4,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:real list") ASSUME_TAC)),4,5;
    (?(q':(real)list).
         (poly:(real)list->real->real) (r:(real)list) =
         (poly:(real)list->real->real)
         ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
         (q':(real)list)))
    ==> (?(q':(real)list).
             (poly:(real)list->real->real) (q:(real)list) =
             (poly:(real)list->real->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              (p:(real)list)
             (q':(real)list)))
    ==> (?(q:(real)list).
             (poly:(real)list->real->real) (r:(real)list) =
             (poly:(real)list->real->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              (p:(real)list)
             (q:(real)list))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:real list") ASSUME_TAC)),3;
    (?(q':(real)list).
         (poly:(real)list->real->real) (q:(real)list) =
         (poly:(real)list->real->real)
         ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
         (q':(real)list))) /\
    (?(q':(real)list).
         (poly:(real)list->real->real) (r:(real)list) =
         (poly:(real)list->real->real)
         ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
         (q':(real)list)))
    ==> (?(q:(real)list).
             (poly:(real)list->real->real) (r:(real)list) =
             (poly:(real)list->real->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              (p:(real)list)
             (q:(real)list))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN MP_TAC)),8;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides]),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let POLY_DIVIDES_EXP = Miz3_inline.prove
 (`!p m n. m <= n ==> (p exp m) divides (p exp n)`,
  ("@binding:Library/poly.ml:690:4:POLY_DIVIDES_EXP:0", {miz|!(p:(real)list) (m:num) (n:num).
    (m:num) <= (n:num)
    ==> (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list) (p:(real)list) (m:num))
        ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num)) [1]
proof
  !(m:num) (n:num) (p:(real)list).
      (m:num) <= (n:num)
      ==> (poly_divides:(real)list->(real)list->bool)
          ((poly_exp:(real)list->num->(real)list) (p:(real)list)
          (m:num))
          ((poly_exp:(real)list->num->(real)list) (p:(real)list)
          (n:num)) [2]
  proof
    let m n be num;
    let p be (real)list;
    !(d:num).
        (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list) (p:(real)list) (m:num))
        ((poly_exp:(real)list->num->(real)list) (p:(real)list)
        ((m:num) + (d:num))) [3]
    proof
      let d be num;
      (poly_divides:(real)list->(real)list->bool)
      ((poly_exp:(real)list->num->(real)list) (p:(real)list) (m:num))
      ((poly_exp:(real)list->num->(real)list) (p:(real)list)
      ((m:num) + 0)) [4] by REWRITE_TAC [ADD_CLAUSES; POLY_DIVIDES_REFL];
      !(d:num).
          (poly_divides:(real)list->(real)list->bool)
          ((poly_exp:(real)list->num->(real)list) (p:(real)list)
          (m:num))
          ((poly_exp:(real)list->num->(real)list) (p:(real)list)
          ((m:num) + (d:num)))
          ==> (poly_divides:(real)list->(real)list->bool)
              ((poly_exp:(real)list->num->(real)list) (p:(real)list)
              (m:num))
              ((poly_exp:(real)list->num->(real)list) (p:(real)list)
              ((m:num) + (SUC:num->num) (d:num))) [5]
      proof
        let d be num;
        assume (poly_divides:(real)list->(real)list->bool)
               ((poly_exp:(real)list->num->(real)list) (p:(real)list)
               (m:num))
               ((poly_exp:(real)list->num->(real)list) (p:(real)list)
               ((m:num) + (d:num))) [6];
        !(x:real).
            (real_mul:real->real->real)
            ((poly:(real)list->real->real) (p:(real)list) (x:real))
            ((poly:(real)list->real->real)
             ((poly_exp:(real)list->num->(real)list) (p:(real)list)
             ((m:num) + (d:num)))
            (x:real)) =
            (real_mul:real->real->real)
            ((poly:(real)list->real->real)
             ((poly_exp:(real)list->num->(real)list) (p:(real)list)
             ((m:num) + (d:num)))
            (x:real))
            ((poly:(real)list->real->real) (p:(real)list) (x:real)) [7]
          by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),6;
        (poly:(real)list->real->real)
        ((poly_exp:(real)list->num->(real)list) (p:(real)list)
        ((SUC:num->num) ((m:num) + (d:num)))) =
        (poly:(real)list->real->real)
        ((poly_mul:(real)list->(real)list->(real)list)
         ((poly_exp:(real)list->num->(real)list) (p:(real)list)
         ((m:num) + (d:num)))
        (p:(real)list)) [8]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly_exp; FUN_EQ_THM; POLY_MUL]),6,7;
        ?(q:(real)list).
            (poly:(real)list->real->real)
            ((poly_exp:(real)list->num->(real)list) (p:(real)list)
            ((SUC:num->num) ((m:num) + (d:num)))) =
            (poly:(real)list->real->real)
            ((poly_mul:(real)list->(real)list->(real)list)
             ((poly_exp:(real)list->num->(real)list) (p:(real)list)
             ((m:num) + (d:num)))
            (q:(real)list)) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "p:real list")),6,8;
        (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list) (p:(real)list)
        ((m:num) + (d:num)))
        ((poly_exp:(real)list->num->(real)list) (p:(real)list)
        ((SUC:num->num) ((m:num) + (d:num)))) [10]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [divides]),6,9;
        (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list) (p:(real)list) (m:num))
        ((poly_exp:(real)list->num->(real)list) (p:(real)list)
        ((m:num) + (d:num))) /\
        (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list) (p:(real)list)
        ((m:num) + (d:num)))
        ((poly_exp:(real)list->num->(real)list) (p:(real)list)
        ((SUC:num->num) ((m:num) + (d:num)))) [11]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,10;
        ?(q:(real)list).
            (poly_divides:(real)list->(real)list->bool)
            ((poly_exp:(real)list->num->(real)list) (p:(real)list)
            (m:num))
            (q:(real)list) /\
            (poly_divides:(real)list->(real)list->bool) (q:(real)list)
            ((poly_exp:(real)list->num->(real)list) (p:(real)list)
            ((SUC:num->num) ((m:num) + (d:num)))) [12]
          by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "(poly_exp:(real)list->num->(real)list) (p:(real)list) ((m:num) + (d:num))")),6,11;
        (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list) (p:(real)list) (m:num))
        ((poly_exp:(real)list->num->(real)list) (p:(real)list)
        ((SUC:num->num) ((m:num) + (d:num)))) [13]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC POLY_DIVIDES_TRANS),6,12;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES; POLY_DIVIDES_REFL]),6,13;
      !(d:num).
          (poly_divides:(real)list->(real)list->bool)
          ((poly_exp:(real)list->num->(real)list) (p:(real)list)
          (m:num))
          ((poly_exp:(real)list->num->(real)list) (p:(real)list)
          ((m:num) + (d:num))) [14]
        by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "d:num"), (parse_term "d:num"))),14;
    (?(d:num). (n:num) = (m:num) + (d:num))
    ==> (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list) (p:(real)list) (m:num))
        ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num)) [15]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_EXISTS]),15;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let POLY_EXP_DIVIDES = Miz3_inline.prove
 (`!p q m n. (p exp n) divides q /\ m <= n ==> (p exp m) divides q`,
  ("@binding:Library/poly.ml:702:4:POLY_EXP_DIVIDES:0", {miz|!(p:(real)list) (q:(real)list) (m:num) (n:num).
    (poly_divides:(real)list->(real)list->bool)
    ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num))
    (q:(real)list) /\
    (m:num) <= (n:num)
    ==> (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list) (p:(real)list) (m:num))
        (q:(real)list) [1] by MESON_TAC [POLY_DIVIDES_TRANS; POLY_DIVIDES_EXP];
|miz}));;

let POLY_DIVIDES_ADD = Miz3_inline.prove
 (`!p q r. p divides q /\ p divides r ==> p divides (q ++ r)`,
  ("@binding:Library/poly.ml:706:4:POLY_DIVIDES_ADD:0", {miz|!(p:(real)list) (q:(real)list) (r:(real)list).
    (poly_divides:(real)list->(real)list->bool) (p:(real)list)
    (q:(real)list) /\
    (poly_divides:(real)list->(real)list->bool) (p:(real)list)
    (r:(real)list)
    ==> (poly_divides:(real)list->(real)list->bool) (p:(real)list)
        ((poly_add:(real)list->(real)list->(real)list) (q:(real)list)
        (r:(real)list)) [1]
proof
  let p q r be (real)list;
  !(s:(real)list).
      (poly:(real)list->real->real) (r:(real)list) =
      (poly:(real)list->real->real)
      ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
      (s:(real)list))
      ==> (?(q':(real)list).
               (poly:(real)list->real->real) (q:(real)list) =
               (poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                (p:(real)list)
               (q':(real)list)))
      ==> (?(q':(real)list).
               (poly:(real)list->real->real)
               ((poly_add:(real)list->(real)list->(real)list)
                (q:(real)list)
               (r:(real)list)) =
               (poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                (p:(real)list)
               (q':(real)list))) [2]
  proof
    let s be (real)list;
    assume (poly:(real)list->real->real) (r:(real)list) =
           (poly:(real)list->real->real)
           ((poly_mul:(real)list->(real)list->(real)list)
            (p:(real)list)
           (s:(real)list)) [3];
    !(t:(real)list).
        (poly:(real)list->real->real) (q:(real)list) =
        (poly:(real)list->real->real)
        ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
        (t:(real)list))
        ==> (?(q':(real)list).
                 (poly:(real)list->real->real)
                 ((poly_add:(real)list->(real)list->(real)list)
                  (q:(real)list)
                 (r:(real)list)) =
                 (poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  (p:(real)list)
                 (q':(real)list))) [4]
    proof
      let t be (real)list;
      assume (poly:(real)list->real->real) (q:(real)list) =
             (poly:(real)list->real->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              (p:(real)list)
             (t:(real)list)) [5];
      !(x:real).
          (real_add:real->real->real)
          ((real_mul:real->real->real)
           ((poly:(real)list->real->real) (p:(real)list) (x:real))
          ((poly:(real)list->real->real) (t:(real)list) (x:real)))
          ((real_mul:real->real->real)
           ((poly:(real)list->real->real) (p:(real)list) (x:real))
          ((poly:(real)list->real->real) (s:(real)list) (x:real))) =
          (real_mul:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (x:real))
          ((real_add:real->real->real)
           ((poly:(real)list->real->real) (t:(real)list) (x:real))
          ((poly:(real)list->real->real) (s:(real)list) (x:real))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),3,5;
      (poly:(real)list->real->real)
      ((poly_add:(real)list->(real)list->(real)list) (q:(real)list)
      (r:(real)list)) =
      (poly:(real)list->real->real)
      ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
      ((poly_add:(real)list->(real)list->(real)list) (t:(real)list)
      (s:(real)list))) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [FUN_EQ_THM; POLY_ADD; POLY_MUL]),3,5,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "t ++ s")),3,5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:real list") ASSUME_TAC)),3,4;
  (?(q:(real)list).
       (poly:(real)list->real->real) (r:(real)list) =
       (poly:(real)list->real->real)
       ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
       (q:(real)list)))
  ==> (?(q':(real)list).
           (poly:(real)list->real->real) (q:(real)list) =
           (poly:(real)list->real->real)
           ((poly_mul:(real)list->(real)list->(real)list)
            (p:(real)list)
           (q':(real)list)))
  ==> (?(q':(real)list).
           (poly:(real)list->real->real)
           ((poly_add:(real)list->(real)list->(real)list)
            (q:(real)list)
           (r:(real)list)) =
           (poly:(real)list->real->real)
           ((poly_mul:(real)list->(real)list->(real)list)
            (p:(real)list)
           (q':(real)list))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:real list") ASSUME_TAC)),2;
  (?(q':(real)list).
       (poly:(real)list->real->real) (q:(real)list) =
       (poly:(real)list->real->real)
       ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
       (q':(real)list))) /\
  (?(q:(real)list).
       (poly:(real)list->real->real) (r:(real)list) =
       (poly:(real)list->real->real)
       ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
       (q:(real)list)))
  ==> (?(q':(real)list).
           (poly:(real)list->real->real)
           ((poly_add:(real)list->(real)list->(real)list)
            (q:(real)list)
           (r:(real)list)) =
           (poly:(real)list->real->real)
           ((poly_mul:(real)list->(real)list->(real)list)
            (p:(real)list)
           (q':(real)list))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN MP_TAC)),8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides]),9;
|miz}));;

let POLY_DIVIDES_SUB = Miz3_inline.prove
 (`!p q r. p divides q /\ p divides (q ++ r) ==> p divides r`,
  ("@binding:Library/poly.ml:716:4:POLY_DIVIDES_SUB:0", {miz|!(p:(real)list) (q:(real)list) (r:(real)list).
    (poly_divides:(real)list->(real)list->bool) (p:(real)list)
    (q:(real)list) /\
    (poly_divides:(real)list->(real)list->bool) (p:(real)list)
    ((poly_add:(real)list->(real)list->(real)list) (q:(real)list)
    (r:(real)list))
    ==> (poly_divides:(real)list->(real)list->bool) (p:(real)list)
        (r:(real)list) [1]
proof
  !(q:(real)list) (p:(real)list) (r:(real)list).
      (poly_divides:(real)list->(real)list->bool) (p:(real)list)
      (q:(real)list) /\
      (poly_divides:(real)list->(real)list->bool) (p:(real)list)
      ((poly_add:(real)list->(real)list->(real)list) (q:(real)list)
      (r:(real)list))
      ==> (poly_divides:(real)list->(real)list->bool) (p:(real)list)
          (r:(real)list) [2]
  proof
    let q p r be (real)list;
    !(s:(real)list).
        (poly:(real)list->real->real)
        ((poly_add:(real)list->(real)list->(real)list) (q:(real)list)
        (r:(real)list)) =
        (poly:(real)list->real->real)
        ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
        (s:(real)list))
        ==> (?(q':(real)list).
                 (poly:(real)list->real->real) (q:(real)list) =
                 (poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  (p:(real)list)
                 (q':(real)list)))
        ==> (?(q:(real)list).
                 (poly:(real)list->real->real) (r:(real)list) =
                 (poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  (p:(real)list)
                 (q:(real)list))) [3]
    proof
      let s be (real)list;
      assume (poly:(real)list->real->real)
             ((poly_add:(real)list->(real)list->(real)list)
              (q:(real)list)
             (r:(real)list)) =
             (poly:(real)list->real->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              (p:(real)list)
             (s:(real)list)) [4];
      !(t:(real)list).
          (poly:(real)list->real->real) (q:(real)list) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
          (t:(real)list))
          ==> (?(q:(real)list).
                   (poly:(real)list->real->real) (r:(real)list) =
                   (poly:(real)list->real->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    (p:(real)list)
                   (q:(real)list))) [5]
      proof
        let t be (real)list;
        assume (poly:(real)list->real->real) (q:(real)list) =
               (poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                (p:(real)list)
               (t:(real)list)) [6];
        (!(x:real).
             (real_mul:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (x:real))
             ((poly:(real)list->real->real) (s:(real)list) (x:real)) =
             (real_add:real->real->real)
             ((poly:(real)list->real->real) (q:(real)list) (x:real))
             ((poly:(real)list->real->real) (r:(real)list) (x:real)))
        ==> (!(x:real).
                 (real_mul:real->real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (x:real))
                 ((poly:(real)list->real->real) (t:(real)list)
                 (x:real)) =
                 (poly:(real)list->real->real) (q:(real)list) (x:real))
        ==> (!(x:real).
                 (poly:(real)list->real->real) (r:(real)list) (x:real) =
                 (real_mul:real->real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (x:real))
                 ((real_add:real->real->real)
                  ((poly:(real)list->real->real) (s:(real)list)
                  (x:real))
                 ((real_neg:real->real)
                 ((poly:(real)list->real->real) (t:(real)list)
                 (x:real))))) [7]
        proof
          assume !(x:real).
                     (real_mul:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (x:real))
                     ((poly:(real)list->real->real) (s:(real)list)
                     (x:real)) =
                     (real_add:real->real->real)
                     ((poly:(real)list->real->real) (q:(real)list)
                     (x:real))
                     ((poly:(real)list->real->real) (r:(real)list)
                     (x:real)) [8];
          assume !(x:real).
                     (real_mul:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (x:real))
                     ((poly:(real)list->real->real) (t:(real)list)
                     (x:real)) =
                     (poly:(real)list->real->real) (q:(real)list)
                     (x:real) [9];
          !(x:real).
              (poly:(real)list->real->real) (r:(real)list) (x:real) =
              (real_add:real->real->real)
              ((real_add:real->real->real)
               ((poly:(real)list->real->real) (q:(real)list) (x:real))
              ((poly:(real)list->real->real) (r:(real)list) (x:real)))
              ((real_neg:real->real)
              ((poly:(real)list->real->real) (q:(real)list) (x:real))) [10]
            by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),9,8;
          !(x:real).
              (poly:(real)list->real->real) (r:(real)list) (x:real) =
              (real_add:real->real->real)
              ((real_mul:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (x:real))
              ((poly:(real)list->real->real) (s:(real)list) (x:real)))
              ((real_neg:real->real)
              ((real_mul:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (x:real))
              ((poly:(real)list->real->real) (t:(real)list) (x:real)))) [11]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),9,8,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ADD_LDISTRIB; REAL_MUL_RNEG]),9,8,11;
        (!(x:real).
             (poly:(real)list->real->real) (q:(real)list) (x:real) =
             (real_mul:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (x:real))
             ((poly:(real)list->real->real) (t:(real)list) (x:real))) /\
        (!(x:real).
             (real_add:real->real->real)
             ((poly:(real)list->real->real) (q:(real)list) (x:real))
             ((poly:(real)list->real->real) (r:(real)list) (x:real)) =
             (real_mul:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (x:real))
             ((poly:(real)list->real->real) (s:(real)list) (x:real)))
        ==> (!(x:real).
                 (poly:(real)list->real->real) (r:(real)list) (x:real) =
                 (real_mul:real->real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (x:real))
                 ((real_add:real->real->real)
                  ((poly:(real)list->real->real) (s:(real)list)
                  (x:real))
                 ((real_neg:real->real)
                 ((poly:(real)list->real->real) (t:(real)list)
                 (x:real))))) [12]
          by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)),7;
        (poly:(real)list->real->real) (q:(real)list) =
        (poly:(real)list->real->real)
        ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
        (t:(real)list)) /\
        (poly:(real)list->real->real)
        ((poly_add:(real)list->(real)list->(real)list) (q:(real)list)
        (r:(real)list)) =
        (poly:(real)list->real->real)
        ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
        (s:(real)list))
        ==> (poly:(real)list->real->real) (r:(real)list) =
            (poly:(real)list->real->real)
            ((poly_mul:(real)list->(real)list->(real)list)
             (p:(real)list)
            ((poly_add:(real)list->(real)list->(real)list)
             (s:(real)list)
            ((poly_neg:(real)list->(real)list) (t:(real)list)))) [13]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_ADD; POLY_MUL; POLY_NEG]),12;
        (poly:(real)list->real->real) (r:(real)list) =
        (poly:(real)list->real->real)
        ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
        ((poly_add:(real)list->(real)list->(real)list) (s:(real)list)
        ((poly_neg:(real)list->(real)list) (t:(real)list)))) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),4,6,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "s ++ neg(t)")),4,6,14;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:real list") ASSUME_TAC)),4,5;
    (?(q':(real)list).
         (poly:(real)list->real->real)
         ((poly_add:(real)list->(real)list->(real)list) (q:(real)list)
         (r:(real)list)) =
         (poly:(real)list->real->real)
         ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
         (q':(real)list)))
    ==> (?(q':(real)list).
             (poly:(real)list->real->real) (q:(real)list) =
             (poly:(real)list->real->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              (p:(real)list)
             (q':(real)list)))
    ==> (?(q:(real)list).
             (poly:(real)list->real->real) (r:(real)list) =
             (poly:(real)list->real->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              (p:(real)list)
             (q:(real)list))) [15]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:real list") ASSUME_TAC)),3;
    (?(q':(real)list).
         (poly:(real)list->real->real) (q:(real)list) =
         (poly:(real)list->real->real)
         ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
         (q':(real)list))) /\
    (?(q':(real)list).
         (poly:(real)list->real->real)
         ((poly_add:(real)list->(real)list->(real)list) (q:(real)list)
         (r:(real)list)) =
         (poly:(real)list->real->real)
         ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
         (q':(real)list)))
    ==> (?(q:(real)list).
             (poly:(real)list->real->real) (r:(real)list) =
             (poly:(real)list->real->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              (p:(real)list)
             (q:(real)list))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN MP_TAC)),15;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides]),16;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let POLY_DIVIDES_SUB2 = Miz3_inline.prove
 (`!p q r. p divides r /\ p divides (q ++ r) ==> p divides q`,
  ("@binding:Library/poly.ml:729:4:POLY_DIVIDES_SUB2:0", {miz|!(p:(real)list) (q:(real)list) (r:(real)list).
    (poly_divides:(real)list->(real)list->bool) (p:(real)list)
    (r:(real)list) /\
    (poly_divides:(real)list->(real)list->bool) (p:(real)list)
    ((poly_add:(real)list->(real)list->(real)list) (q:(real)list)
    (r:(real)list))
    ==> (poly_divides:(real)list->(real)list->bool) (p:(real)list)
        (q:(real)list) [1]
proof
  !(r:(real)list) (p:(real)list) (q:(real)list).
      (poly_divides:(real)list->(real)list->bool) (p:(real)list)
      ((poly_add:(real)list->(real)list->(real)list) (q:(real)list)
      (r:(real)list))
      ==> (poly_divides:(real)list->(real)list->bool) (p:(real)list)
          (r:(real)list)
      ==> (poly_divides:(real)list->(real)list->bool) (p:(real)list)
          (q:(real)list) [2]
  proof
    let r p q be (real)list;
    assume (poly_divides:(real)list->(real)list->bool) (p:(real)list)
           ((poly_add:(real)list->(real)list->(real)list)
            (q:(real)list)
           (r:(real)list)) [3];
    assume (poly_divides:(real)list->(real)list->bool) (p:(real)list)
           (r:(real)list) [4];
    !(s:(real)list).
        (!(x:real).
             (real_add:real->real->real)
             ((poly:(real)list->real->real) (q:(real)list) (x:real))
             ((poly:(real)list->real->real) (r:(real)list) (x:real)) =
             (real_mul:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (x:real))
             ((poly:(real)list->real->real) (s:(real)list) (x:real)))
        ==> (?(q':(real)list).
                 !(x:real).
                     (real_add:real->real->real)
                     ((poly:(real)list->real->real) (r:(real)list)
                     (x:real))
                     ((poly:(real)list->real->real) (q:(real)list)
                     (x:real)) =
                     (real_mul:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (x:real))
                     ((poly:(real)list->real->real) (q':(real)list)
                     (x:real))) [5]
    proof
      let s be (real)list;
      assume !(x:real).
                 (real_add:real->real->real)
                 ((poly:(real)list->real->real) (q:(real)list)
                 (x:real))
                 ((poly:(real)list->real->real) (r:(real)list)
                 (x:real)) =
                 (real_mul:real->real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (x:real))
                 ((poly:(real)list->real->real) (s:(real)list)
                 (x:real)) [6];
      !(x:real).
          (real_add:real->real->real)
          ((poly:(real)list->real->real) (r:(real)list) (x:real))
          ((poly:(real)list->real->real) (q:(real)list) (x:real)) =
          (real_mul:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (x:real))
          ((poly:(real)list->real->real) (s:(real)list) (x:real)) [7]
      proof
        let x be real;
        (real_add:real->real->real)
        ((poly:(real)list->real->real) (q:(real)list) (x:real))
        ((poly:(real)list->real->real) (r:(real)list) (x:real)) =
        (real_mul:real->real->real)
        ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((poly:(real)list->real->real) (s:(real)list) (x:real))
        ==> (real_add:real->real->real)
            ((poly:(real)list->real->real) (r:(real)list) (x:real))
            ((poly:(real)list->real->real) (q:(real)list) (x:real)) =
            (real_mul:real->real->real)
            ((poly:(real)list->real->real) (p:(real)list) (x:real))
            ((poly:(real)list->real->real) (s:(real)list) (x:real)) [8]
          by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),4;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM ((o) MP_TAC (SPEC (parse_term "x:real")))),4,6,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "s:real list")),4,6,7;
    (?(q':(real)list).
         !(x:real).
             (real_add:real->real->real)
             ((poly:(real)list->real->real) (q:(real)list) (x:real))
             ((poly:(real)list->real->real) (r:(real)list) (x:real)) =
             (real_mul:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (x:real))
             ((poly:(real)list->real->real) (q':(real)list) (x:real)))
    ==> (?(q':(real)list).
             !(x:real).
                 (real_add:real->real->real)
                 ((poly:(real)list->real->real) (r:(real)list)
                 (x:real))
                 ((poly:(real)list->real->real) (q:(real)list)
                 (x:real)) =
                 (real_mul:real->real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (x:real))
                 ((poly:(real)list->real->real) (q':(real)list)
                 (x:real))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "s:real list"))),4,5;
    (poly_divides:(real)list->(real)list->bool) (p:(real)list)
    ((poly_add:(real)list->(real)list->(real)list) (q:(real)list)
    (r:(real)list))
    ==> (poly_divides:(real)list->(real)list->bool) (p:(real)list)
        ((poly_add:(real)list->(real)list->(real)list) (r:(real)list)
        (q:(real)list)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [divides; POLY_ADD; FUN_EQ_THM; POLY_MUL]),4,9;
    (poly_divides:(real)list->(real)list->bool) (p:(real)list)
    ((poly_add:(real)list->(real)list->(real)list) (r:(real)list)
    (q:(real)list)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(poly_divides:(real)list->(real)list->bool) (p:(real)list)\n((poly_add:(real)list->(real)list->(real)list) (q:(real)list) (r:(real)list))")),4,3,10;
    (poly_divides:(real)list->(real)list->bool) (p:(real)list)
    (r:(real)list) /\
    (poly_divides:(real)list->(real)list->bool) (p:(real)list)
    ((poly_add:(real)list->(real)list->(real)list) (r:(real)list)
    (q:(real)list)) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,11;
    ?(q':(real)list).
        (poly_divides:(real)list->(real)list->bool) (p:(real)list)
        (q':(real)list) /\
        (poly_divides:(real)list->(real)list->bool) (p:(real)list)
        ((poly_add:(real)list->(real)list->(real)list) (q':(real)list)
        (q:(real)list)) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "r:real list")),4,3,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC POLY_DIVIDES_SUB),4,3,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let POLY_DIVIDES_ZERO = Miz3_inline.prove
 (`!p q. (poly p = poly []) ==> q divides p`,
  ("@binding:Library/poly.ml:740:4:POLY_DIVIDES_ZERO:0", {miz|!(p:(real)list) (q:(real)list).
    (poly:(real)list->real->real) (p:(real)list) =
    (poly:(real)list->real->real) []
    ==> (poly_divides:(real)list->(real)list->bool) (q:(real)list)
        (p:(real)list) [1]
proof
  !(q:(real)list) (p:(real)list).
      (poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) []
      ==> (poly_divides:(real)list->(real)list->bool) (q:(real)list)
          (p:(real)list) [2]
  proof
    let q p be (real)list;
    (poly:(real)list->real->real) (p:(real)list) =
    (poly:(real)list->real->real) []
    ==> (poly_divides:(real)list->(real)list->bool) (q:(real)list)
        (p:(real)list) [3]
    proof
      assume (poly:(real)list->real->real) (p:(real)list) =
             (poly:(real)list->real->real) [] [4];
      (poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real)
      ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list) []) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [FUN_EQ_THM; POLY_MUL; poly; REAL_MUL_RZERO]),4;
      ?(q':(real)list).
          (poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
          (q':(real)list)) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "[]:real list")),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [divides]),4,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* At last, we can consider the order of a root.                             *)
(* ------------------------------------------------------------------------- *)

let POLY_ORDER_EXISTS = Miz3_inline.prove
 (`!a d. !p. (LENGTH p = d) /\ ~(poly p = poly [])
             ==> ?n. ([--a; &1] exp n) divides p /\
                     ~(([--a; &1] exp (SUC n)) divides p)`,
  ("@binding:Library/poly.ml:750:4:POLY_ORDER_EXISTS:0", {miz|!(a:real) (d:num) (p:(real)list).
    (LENGTH:(real)list->num) (p:(real)list) = (d:num) /\
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) [])
    ==> (?(n:num).
             (poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (n:num))
             (p:(real)list) /\
             ~(poly_divides:(real)list->(real)list->bool)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((SUC:num->num) (n:num)))
              (p:(real)list)) [1]
proof
  let a be real;
  !(mulexp:num->(real)list->(real)list->(real)list).
      (!(p:(real)list) (q:(real)list) (n:num).
           (mulexp:num->(real)list->(real)list->(real)list)
           ((SUC:num->num) (n:num))
           (p:(real)list)
           (q:(real)list) =
           (poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
           ((mulexp:num->(real)list->(real)list->(real)list) (n:num)
            (p:(real)list)
           (q:(real)list)))
      ==> (!(p:(real)list) (q:(real)list).
               (mulexp:num->(real)list->(real)list->(real)list) 0
               (p:(real)list)
               (q:(real)list) =
               (q:(real)list))
      ==> (!(d:num) (p:(real)list).
               (LENGTH:(real)list->num) (p:(real)list) = (d:num) /\
               ~((poly:(real)list->real->real) (p:(real)list) =
                 (poly:(real)list->real->real) [])
               ==> (?(n:num).
                        (poly_divides:(real)list->(real)list->bool)
                        ((poly_exp:(real)list->num->(real)list)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1]
                        (n:num))
                        (p:(real)list) /\
                        ~(poly_divides:(real)list->(real)list->bool)
                         ((poly_exp:(real)list->num->(real)list)
                          [(real_neg:real->real) (a:real);
                           (real_of_num:num->real)1]
                         ((SUC:num->num) (n:num)))
                         (p:(real)list))) [2]
  proof
    let mulexp be num->(real)list->(real)list->(real)list;
    assume !(p:(real)list) (q:(real)list) (n:num).
               (mulexp:num->(real)list->(real)list->(real)list)
               ((SUC:num->num) (n:num))
               (p:(real)list)
               (q:(real)list) =
               (poly_mul:(real)list->(real)list->(real)list)
               (p:(real)list)
               ((mulexp:num->(real)list->(real)list->(real)list)
                (n:num)
                (p:(real)list)
               (q:(real)list)) [3];
    assume !(p:(real)list) (q:(real)list).
               (mulexp:num->(real)list->(real)list->(real)list) 0
               (p:(real)list)
               (q:(real)list) =
               (q:(real)list) [4];
    !(p:(real)list).
        (p:(real)list) = [] /\
        ~((poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real) [])
        ==> (?(n:num) (q:(real)list).
                 (p:(real)list) =
                 (mulexp:num->(real)list->(real)list->(real)list)
                 (n:num)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                 (q:(real)list) /\
                 ~((poly:(real)list->real->real) (q:(real)list)
                   (a:real) =
                   (real_of_num:num->real)0)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),4,3;
    !(p:(real)list).
        (LENGTH:(real)list->num) (p:(real)list) = 0 /\
        ~((poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real) [])
        ==> (?(n:num) (q:(real)list).
                 (p:(real)list) =
                 (mulexp:num->(real)list->(real)list->(real)list)
                 (n:num)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                 (q:(real)list) /\
                 ~((poly:(real)list->real->real) (q:(real)list)
                   (a:real) =
                   (real_of_num:num->real)0)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LENGTH_EQ_NIL]),4,3,5;
    !(d:num).
        (!(p:(real)list).
             (LENGTH:(real)list->num) (p:(real)list) = (d:num) /\
             ~((poly:(real)list->real->real) (p:(real)list) =
               (poly:(real)list->real->real) [])
             ==> (?(n:num) (q:(real)list).
                      (p:(real)list) =
                      (mulexp:num->(real)list->(real)list->(real)list)
                      (n:num)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                      (q:(real)list) /\
                      ~((poly:(real)list->real->real) (q:(real)list)
                        (a:real) =
                        (real_of_num:num->real)0)))
        ==> (!(p:(real)list).
                 (LENGTH:(real)list->num) (p:(real)list) =
                 (SUC:num->num) (d:num) /\
                 ~((poly:(real)list->real->real) (p:(real)list) =
                   (poly:(real)list->real->real) [])
                 ==> (?(n:num) (q:(real)list).
                          (p:(real)list) =
                          (mulexp:num->(real)list->(real)list->(real)list)
                          (n:num)
                          [(real_neg:real->real) (a:real);
                           (real_of_num:num->real)1]
                          (q:(real)list) /\
                          ~((poly:(real)list->real->real)
                            (q:(real)list)
                            (a:real) =
                            (real_of_num:num->real)0))) [7]
    proof
      let d be num;
      assume !(p:(real)list).
                 (LENGTH:(real)list->num) (p:(real)list) = (d:num) /\
                 ~((poly:(real)list->real->real) (p:(real)list) =
                   (poly:(real)list->real->real) [])
                 ==> (?(n:num) (q:(real)list).
                          (p:(real)list) =
                          (mulexp:num->(real)list->(real)list->(real)list)
                          (n:num)
                          [(real_neg:real->real) (a:real);
                           (real_of_num:num->real)1]
                          (q:(real)list) /\
                          ~((poly:(real)list->real->real)
                            (q:(real)list)
                            (a:real) =
                            (real_of_num:num->real)0)) [8];
      !(p:(real)list).
          (LENGTH:(real)list->num) (p:(real)list) =
          (SUC:num->num) (d:num) /\
          ~((poly:(real)list->real->real) (p:(real)list) =
            (poly:(real)list->real->real) [])
          ==> (?(n:num) (q:(real)list).
                   (p:(real)list) =
                   (mulexp:num->(real)list->(real)list->(real)list)
                   (n:num)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                   (q:(real)list) /\
                   ~((poly:(real)list->real->real) (q:(real)list)
                     (a:real) =
                     (real_of_num:num->real)0)) [9]
      proof
        let p be (real)list;
        (poly:(real)list->real->real) (p:(real)list) (a:real) =
        (real_of_num:num->real)0
        ==> (LENGTH:(real)list->num) (p:(real)list) =
            (SUC:num->num) (d:num) /\
            ~((poly:(real)list->real->real) (p:(real)list) =
              (poly:(real)list->real->real) [])
        ==> (?(n:num) (q:(real)list).
                 (p:(real)list) =
                 (mulexp:num->(real)list->(real)list->(real)list)
                 (n:num)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                 (q:(real)list) /\
                 ~((poly:(real)list->real->real) (q:(real)list)
                   (a:real) =
                   (real_of_num:num->real)0)) [10]
        proof
          assume (poly:(real)list->real->real) (p:(real)list) (a:real) =
                 (real_of_num:num->real)0 [11];
          ~((poly:(real)list->real->real) (p:(real)list) =
            (poly:(real)list->real->real) [])
          ==> (LENGTH:(real)list->num) (p:(real)list) =
              (SUC:num->num) (d:num)
          ==> (?(n:num) (q:(real)list).
                   (p:(real)list) =
                   (mulexp:num->(real)list->(real)list->(real)list)
                   (n:num)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                   (q:(real)list) /\
                   ~((poly:(real)list->real->real) (q:(real)list)
                     (a:real) =
                     (real_of_num:num->real)0)) [12]
          proof
            assume ~((poly:(real)list->real->real) (p:(real)list) =
                     (poly:(real)list->real->real) []) [13];
            assume (LENGTH:(real)list->num) (p:(real)list) =
                   (SUC:num->num) (d:num) [14];
            (p:(real)list) = []
            ==> (?(n:num) (q:(real)list).
                     (p:(real)list) =
                     (mulexp:num->(real)list->(real)list->(real)list)
                     (n:num)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                     (q:(real)list) /\
                     ~((poly:(real)list->real->real) (q:(real)list)
                       (a:real) =
                       (real_of_num:num->real)0)) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,8,14,13;
            !(q:(real)list).
                ~((poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (q:(real)list)) =
                  (poly:(real)list->real->real) [])
                ==> (LENGTH:(real)list->num)
                    ((poly_mul:(real)list->(real)list->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    (q:(real)list)) =
                    (SUC:num->num) (d:num)
                ==> (?(n:num) (q':(real)list).
                         (poly_mul:(real)list->(real)list->(real)list)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1]
                         (q:(real)list) =
                         (mulexp:num->(real)list->(real)list->(real)list)
                         (n:num)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1]
                         (q':(real)list) /\
                         ~((poly:(real)list->real->real)
                           (q':(real)list)
                           (a:real) =
                           (real_of_num:num->real)0)) [16]
            proof
              let q be (real)list;
              assume ~((poly:(real)list->real->real)
                       ((poly_mul:(real)list->(real)list->(real)list)
                        [(real_neg:real->real) (a:real);
                         (real_of_num:num->real)1]
                       (q:(real)list)) =
                       (poly:(real)list->real->real) []) [17];
              assume (LENGTH:(real)list->num)
                     ((poly_mul:(real)list->(real)list->(real)list)
                     [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                     (q:(real)list)) =
                     (SUC:num->num) (d:num) [18];
              ~((poly:(real)list->real->real)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1] =
                (poly:(real)list->real->real) []) /\
              ~((poly:(real)list->real->real) (q:(real)list) =
                (poly:(real)list->real->real) [])
              ==> (LENGTH:(real)list->num) (q:(real)list) = (d:num)
              ==> ((LENGTH:(real)list->num) (q:(real)list) = (d:num) /\
                   ~((poly:(real)list->real->real) (q:(real)list) =
                     (poly:(real)list->real->real) [])
                   ==> (?(n:num) (q':(real)list).
                            (q:(real)list) =
                            (mulexp:num->(real)list->(real)list->(real)list)
                            (n:num)
                            [(real_neg:real->real) (a:real);
                             (real_of_num:num->real)1]
                            (q':(real)list) /\
                            ~((poly:(real)list->real->real)
                              (q':(real)list)
                              (a:real) =
                              (real_of_num:num->real)0)))
              ==> (?(n:num) (q':(real)list).
                       (poly_mul:(real)list->(real)list->(real)list)
                       [(real_neg:real->real) (a:real);
                        (real_of_num:num->real)1]
                       (q:(real)list) =
                       (mulexp:num->(real)list->(real)list->(real)list)
                       (n:num)
                       [(real_neg:real->real) (a:real);
                        (real_of_num:num->real)1]
                       (q':(real)list) /\
                       ~((poly:(real)list->real->real) (q':(real)list)
                         (a:real) =
                         (real_of_num:num->real)0)) [19]
              proof
                assume ~((poly:(real)list->real->real)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1] =
                         (poly:(real)list->real->real) []) /\
                       ~((poly:(real)list->real->real) (q:(real)list) =
                         (poly:(real)list->real->real) []) [20];
                assume (LENGTH:(real)list->num) (q:(real)list) =
                       (d:num) [21];
                !(n:num) (s:(real)list).
                    ~((poly:(real)list->real->real) (s:(real)list)
                      (a:real) =
                      (real_of_num:num->real)0)
                    ==> (q:(real)list) =
                        (mulexp:num->(real)list->(real)list->(real)list)
                        (n:num)
                        [(real_neg:real->real) (a:real);
                         (real_of_num:num->real)1]
                        (s:(real)list)
                    ==> (?(n:num) (q':(real)list).
                             (poly_mul:(real)list->(real)list->(real)list)
                             [(real_neg:real->real) (a:real);
                              (real_of_num:num->real)1]
                             (q:(real)list) =
                             (mulexp:num->(real)list->(real)list->(real)list)
                             (n:num)
                             [(real_neg:real->real) (a:real);
                              (real_of_num:num->real)1]
                             (q':(real)list) /\
                             ~((poly:(real)list->real->real)
                               (q':(real)list)
                               (a:real) =
                               (real_of_num:num->real)0)) [22]
                proof
                  let n be num;
                  let s be (real)list;
                  assume ~((poly:(real)list->real->real) (s:(real)list)
                           (a:real) =
                           (real_of_num:num->real)0) [23];
                  assume (q:(real)list) =
                         (mulexp:num->(real)list->(real)list->(real)list)
                         (n:num)
                         [(real_neg:real->real) (a:real);
                         (real_of_num:num->real)1]
                         (s:(real)list) [24];
                  (poly_mul:(real)list->(real)list->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                  (q:(real)list) =
                  (mulexp:num->(real)list->(real)list->(real)list)
                  ((SUC:num->num) (n:num))
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                  (s:(real)list) /\
                  ~((poly:(real)list->real->real) (s:(real)list)
                    (a:real) =
                    (real_of_num:num->real)0) [25]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,21,20,24,23;
                  ?(q':(real)list).
                      (poly_mul:(real)list->(real)list->(real)list)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                      (q:(real)list) =
                      (mulexp:num->(real)list->(real)list->(real)list)
                      ((SUC:num->num) (n:num))
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                      (q':(real)list) /\
                      ~((poly:(real)list->real->real) (q':(real)list)
                        (a:real) =
                        (real_of_num:num->real)0) [26]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s:real list")),4,3,21,20,24,23,25;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "SUC n")),4,3,21,20,24,23,26;
                (?(n:num) (q':(real)list).
                     (q:(real)list) =
                     (mulexp:num->(real)list->(real)list->(real)list)
                     (n:num)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                     (q':(real)list) /\
                     ~((poly:(real)list->real->real) (q':(real)list)
                       (a:real) =
                       (real_of_num:num->real)0))
                ==> (?(n:num) (q':(real)list).
                         (poly_mul:(real)list->(real)list->(real)list)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1]
                         (q:(real)list) =
                         (mulexp:num->(real)list->(real)list->(real)list)
                         (n:num)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1]
                         (q':(real)list) /\
                         ~((poly:(real)list->real->real)
                           (q':(real)list)
                           (a:real) =
                           (real_of_num:num->real)0)) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "n:num")
     (X_CHOOSE_THEN (parse_term "s:real list") STRIP_ASSUME_TAC))),4,3,21,20,22;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,21,20,27;
              ((LENGTH:(real)list->num) (q:(real)list) = (d:num) /\
               ~((poly:(real)list->real->real) (q:(real)list) =
                 (poly:(real)list->real->real) [])
               ==> (?(n:num) (q':(real)list).
                        (q:(real)list) =
                        (mulexp:num->(real)list->(real)list->(real)list)
                        (n:num)
                        [(real_neg:real->real) (a:real);
                         (real_of_num:num->real)1]
                        (q':(real)list) /\
                        ~((poly:(real)list->real->real) (q':(real)list)
                          (a:real) =
                          (real_of_num:num->real)0)))
              ==> (?(n:num) (q':(real)list).
                       (poly_mul:(real)list->(real)list->(real)list)
                       [(real_neg:real->real) (a:real);
                        (real_of_num:num->real)1]
                       (q:(real)list) =
                       (mulexp:num->(real)list->(real)list->(real)list)
                       (n:num)
                       [(real_neg:real->real) (a:real);
                        (real_of_num:num->real)1]
                       (q':(real)list) /\
                       ~((poly:(real)list->real->real) (q':(real)list)
                         (a:real) =
                         (real_of_num:num->real)0)) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC
  (REWRITE_RULE [POLY_LENGTH_MUL; POLY_ENTIRE; DE_MORGAN_THM; SUC_INJ])),4,3,18,17,19;
              (!(p:(real)list).
                   (LENGTH:(real)list->num) (p:(real)list) = (d:num) /\
                   ~((poly:(real)list->real->real) (p:(real)list) =
                     (poly:(real)list->real->real) [])
                   ==> (?(n:num) (q:(real)list).
                            (p:(real)list) =
                            (mulexp:num->(real)list->(real)list->(real)list)
                            (n:num)
                            [(real_neg:real->real) (a:real);
                             (real_of_num:num->real)1]
                            (q:(real)list) /\
                            ~((poly:(real)list->real->real)
                              (q:(real)list)
                              (a:real) =
                              (real_of_num:num->real)0)))
              ==> (?(n:num) (q':(real)list).
                       (poly_mul:(real)list->(real)list->(real)list)
                       [(real_neg:real->real) (a:real);
                        (real_of_num:num->real)1]
                       (q:(real)list) =
                       (mulexp:num->(real)list->(real)list->(real)list)
                       (n:num)
                       [(real_neg:real->real) (a:real);
                        (real_of_num:num->real)1]
                       (q':(real)list) /\
                       ~((poly:(real)list->real->real) (q':(real)list)
                         (a:real) =
                         (real_of_num:num->real)0)) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "q:real list")))),4,3,18,17,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!p. (LENGTH p = d) /\\ ~(poly p = poly [])\n            ==> ?n q. (p = mulexp (n:num) [--a; &1] q) /\\\n                      ~(poly q a = &0)")),4,3,8,18,17,29;
            (?(q:(real)list).
                 (p:(real)list) =
                 (poly_mul:(real)list->(real)list->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                 (q:(real)list))
            ==> (?(n:num) (q:(real)list).
                     (p:(real)list) =
                     (mulexp:num->(real)list->(real)list->(real)list)
                     (n:num)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                     (q:(real)list) /\
                     ~((poly:(real)list->real->real) (q:(real)list)
                       (a:real) =
                       (real_of_num:num->real)0)) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:real list") SUBST_ALL_TAC)),4,3,8,14,13,16;
            (p:(real)list) = [] \/
            (?(q:(real)list).
                 (p:(real)list) =
                 (poly_mul:(real)list->(real)list->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                 (q:(real)list))
            ==> (?(n:num) (q:(real)list).
                     (p:(real)list) =
                     (mulexp:num->(real)list->(real)list->(real)list)
                     (n:num)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                     (q:(real)list) /\
                     ~((poly:(real)list->real->real) (q:(real)list)
                       (a:real) =
                       (real_of_num:num->real)0)) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),4,3,8,14,13,15,30;
            (poly:(real)list->real->real) (p:(real)list) (a:real) =
            (real_of_num:num->real)0
            ==> (?(n:num) (q:(real)list).
                     (p:(real)list) =
                     (mulexp:num->(real)list->(real)list->(real)list)
                     (n:num)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                     (q:(real)list) /\
                     ~((poly:(real)list->real->real) (q:(real)list)
                       (a:real) =
                       (real_of_num:num->real)0)) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (REWRITE_RULE [POLY_LINEAR_DIVIDES]))),4,3,8,14,13,31;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "poly p a = &0")),4,3,8,11,14,13,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),4,3,8,11,12;
        ~((poly:(real)list->real->real) (p:(real)list) (a:real) =
          (real_of_num:num->real)0)
        ==> (LENGTH:(real)list->num) (p:(real)list) =
            (SUC:num->num) (d:num) /\
            ~((poly:(real)list->real->real) (p:(real)list) =
              (poly:(real)list->real->real) [])
        ==> (?(n:num) (q:(real)list).
                 (p:(real)list) =
                 (mulexp:num->(real)list->(real)list->(real)list)
                 (n:num)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                 (q:(real)list) /\
                 ~((poly:(real)list->real->real) (q:(real)list)
                   (a:real) =
                   (real_of_num:num->real)0)) [33]
        proof
          assume ~((poly:(real)list->real->real) (p:(real)list)
                   (a:real) =
                   (real_of_num:num->real)0) [34];
          ~((poly:(real)list->real->real) (p:(real)list) =
            (poly:(real)list->real->real) [])
          ==> (LENGTH:(real)list->num) (p:(real)list) =
              (SUC:num->num) (d:num)
          ==> (?(n:num) (q:(real)list).
                   (p:(real)list) =
                   (mulexp:num->(real)list->(real)list->(real)list)
                   (n:num)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                   (q:(real)list) /\
                   ~((poly:(real)list->real->real) (q:(real)list)
                     (a:real) =
                     (real_of_num:num->real)0)) [35]
          proof
            assume ~((poly:(real)list->real->real) (p:(real)list) =
                     (poly:(real)list->real->real) []) [36];
            assume (LENGTH:(real)list->num) (p:(real)list) =
                   (SUC:num->num) (d:num) [37];
            (p:(real)list) =
            (mulexp:num->(real)list->(real)list->(real)list) 0
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (p:(real)list) /\
            ~((poly:(real)list->real->real) (p:(real)list) (a:real) =
              (real_of_num:num->real)0) [38]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,8,34,37,36;
            ?(q:(real)list).
                (p:(real)list) =
                (mulexp:num->(real)list->(real)list->(real)list) 0
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
                (q:(real)list) /\
                ~((poly:(real)list->real->real) (q:(real)list) (a:real) =
                  (real_of_num:num->real)0) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:real list")),4,3,8,34,37,36,38;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),4,3,8,34,37,36,39;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),4,3,8,34,35;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "poly p a = &0")),4,3,8,10,33;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,3,8,9;
    !(d:num) (p:(real)list).
        (LENGTH:(real)list->num) (p:(real)list) = (d:num) /\
        ~((poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real) [])
        ==> (?(n:num) (q:(real)list).
                 (p:(real)list) =
                 (mulexp:num->(real)list->(real)list->(real)list)
                 (n:num)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                 (q:(real)list) /\
                 ~((poly:(real)list->real->real) (q:(real)list)
                   (a:real) =
                   (real_of_num:num->real)0)) [40]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),4,3,6,7;
    (!(d:num) (p:(real)list).
         (LENGTH:(real)list->num) (p:(real)list) = (d:num) /\
         ~((poly:(real)list->real->real) (p:(real)list) =
           (poly:(real)list->real->real) [])
         ==> (?(n:num) (q:(real)list).
                  (p:(real)list) =
                  (mulexp:num->(real)list->(real)list->(real)list)
                  (n:num)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                  (q:(real)list) /\
                  ~((poly:(real)list->real->real) (q:(real)list)
                    (a:real) =
                    (real_of_num:num->real)0)))
    ==> (!(d:num) (p:(real)list).
             (LENGTH:(real)list->num) (p:(real)list) = (d:num) /\
             ~((poly:(real)list->real->real) (p:(real)list) =
               (poly:(real)list->real->real) [])
             ==> (?(n:num).
                      (poly_divides:(real)list->(real)list->bool)
                      ((poly_exp:(real)list->num->(real)list)
                       [(real_neg:real->real) (a:real);
                        (real_of_num:num->real)1]
                      (n:num))
                      (p:(real)list) /\
                      ~(poly_divides:(real)list->(real)list->bool)
                       ((poly_exp:(real)list->num->(real)list)
                        [(real_neg:real->real) (a:real);
                         (real_of_num:num->real)1]
                       ((SUC:num->num) (n:num)))
                       (p:(real)list))) [41]
    proof
      assume !(d:num) (p:(real)list).
                 (LENGTH:(real)list->num) (p:(real)list) = (d:num) /\
                 ~((poly:(real)list->real->real) (p:(real)list) =
                   (poly:(real)list->real->real) [])
                 ==> (?(n:num) (q:(real)list).
                          (p:(real)list) =
                          (mulexp:num->(real)list->(real)list->(real)list)
                          (n:num)
                          [(real_neg:real->real) (a:real);
                           (real_of_num:num->real)1]
                          (q:(real)list) /\
                          ~((poly:(real)list->real->real)
                            (q:(real)list)
                            (a:real) =
                            (real_of_num:num->real)0)) [42];
      !(d:num) (p:(real)list).
          (LENGTH:(real)list->num) (p:(real)list) = (d:num) /\
          ~((poly:(real)list->real->real) (p:(real)list) =
            (poly:(real)list->real->real) [])
          ==> (?(n:num).
                   (poly_divides:(real)list->(real)list->bool)
                   ((poly_exp:(real)list->num->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   (n:num))
                   (p:(real)list) /\
                   ~(poly_divides:(real)list->(real)list->bool)
                    ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    ((SUC:num->num) (n:num)))
                    (p:(real)list)) [43]
      proof
        let d be num;
        let p be (real)list;
        !(n:num) (s:(real)list).
            ~((poly:(real)list->real->real) (s:(real)list) (a:real) =
              (real_of_num:num->real)0)
            ==> (p:(real)list) =
                (mulexp:num->(real)list->(real)list->(real)list)
                (n:num)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
                (s:(real)list)
            ==> (?(n:num).
                     (poly_divides:(real)list->(real)list->bool)
                     ((poly_exp:(real)list->num->(real)list)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     (n:num))
                     (p:(real)list) /\
                     ~(poly_divides:(real)list->(real)list->bool)
                      ((poly_exp:(real)list->num->(real)list)
                       [(real_neg:real->real) (a:real);
                        (real_of_num:num->real)1]
                      ((SUC:num->num) (n:num)))
                      (p:(real)list)) [44]
        proof
          let n be num;
          let s be (real)list;
          assume ~((poly:(real)list->real->real) (s:(real)list)
                   (a:real) =
                   (real_of_num:num->real)0) [45];
          assume (p:(real)list) =
                 (mulexp:num->(real)list->(real)list->(real)list)
                 (n:num)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                 (s:(real)list) [46];
          !(x:real).
              (poly:(real)list->real->real) (s:(real)list) (x:real) =
              (real_mul:real->real->real)
              ((real_add:real->real->real) ((real_of_num:num->real)1)
              ((real_mul:real->real->real) (x:real)
              ((real_of_num:num->real)0)))
              ((poly:(real)list->real->real) (s:(real)list) (x:real)) [47]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,3,42,46,45;
          (poly:(real)list->real->real)
          ((mulexp:num->(real)list->(real)list->(real)list) 0
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (s:(real)list)) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list)
           ((poly_exp:(real)list->num->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           0)
          (s:(real)list)) [48]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [poly_exp; FUN_EQ_THM; POLY_MUL; poly]),4,3,42,46,45,47;
          !(n':num).
              (poly:(real)list->real->real)
              ((mulexp:num->(real)list->(real)list->(real)list)
               (n':num)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              (s:(real)list)) =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               (n':num))
              (s:(real)list))
              ==> (poly:(real)list->real->real)
                  ((mulexp:num->(real)list->(real)list->(real)list)
                   ((SUC:num->num) (n':num))
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (s:(real)list)) =
                  (poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   ((poly_exp:(real)list->num->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   ((SUC:num->num) (n':num)))
                  (s:(real)list)) [49]
          proof
            let n' be num;
            assume (poly:(real)list->real->real)
                   ((mulexp:num->(real)list->(real)list->(real)list)
                    (n':num)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   (s:(real)list)) =
                   (poly:(real)list->real->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    (n':num))
                   (s:(real)list)) [50];
            !(x:real).
                (real_mul:real->real->real)
                ((real_add:real->real->real)
                 ((real_neg:real->real) (a:real))
                ((real_mul:real->real->real) (x:real)
                ((real_add:real->real->real) ((real_of_num:num->real)1)
                ((real_mul:real->real->real) (x:real)
                ((real_of_num:num->real)0)))))
                ((real_mul:real->real->real)
                 ((poly:(real)list->real->real)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (n':num))
                 (x:real))
                ((poly:(real)list->real->real) (s:(real)list) (x:real))) =
                (real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_neg:real->real) (a:real))
                 ((real_mul:real->real->real) (x:real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_mul:real->real->real) (x:real)
                 ((real_of_num:num->real)0)))))
                ((poly:(real)list->real->real)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (n':num))
                (x:real)))
                ((poly:(real)list->real->real) (s:(real)list) (x:real)) [51]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,3,42,46,45,50;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [poly_exp; FUN_EQ_THM; POLY_MUL; poly]),4,3,42,46,45,50,51;
          !(n:num).
              (poly:(real)list->real->real)
              ((mulexp:num->(real)list->(real)list->(real)list) (n:num)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              (s:(real)list)) =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               (n:num))
              (s:(real)list)) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (INDUCT_TAC),4,3,42,46,45,48,49;
          (poly:(real)list->real->real)
          ((mulexp:num->(real)list->(real)list->(real)list) (n:num)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (s:(real)list)) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list)
           ((poly_exp:(real)list->num->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           (n:num))
          (s:(real)list)) [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),4,3,42,46,45,52;
          ?(q:(real)list).
              (poly:(real)list->real->real)
              ((mulexp:num->(real)list->(real)list->(real)list) (n:num)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              (s:(real)list)) =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               (n:num))
              (q:(real)list)) [54]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s:real list")),4,3,42,46,45,53;
          !(r:(real)list).
              (poly:(real)list->real->real)
              ((mulexp:num->(real)list->(real)list->(real)list) (n:num)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              (s:(real)list)) =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((SUC:num->num) (n:num)))
              (r:(real)list))
              ==> (F:bool) [55]
          proof
            let r be (real)list;
            (real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_neg:real->real) (a:real))
             ((real_mul:real->real->real) (a:real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_mul:real->real->real) (a:real)
             ((real_of_num:num->real)0)))))
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((real_mul:real->real->real) (a:real)
            ((real_of_num:num->real)0))))
            ((poly:(real)list->real->real) (r:(real)list) (a:real)) =
            (real_of_num:num->real)0 [56]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),4,3,42,46;
            (poly:(real)list->real->real)
            ((poly_mul:(real)list->(real)list->(real)list)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((SUC:num->num) 0))
            (r:(real)list))
            (a:real) =
            (real_of_num:num->real)0 [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [poly; poly_exp; POLY_MUL]),4,3,42,46,56;
            (poly:(real)list->real->real) (s:(real)list) =
            (poly:(real)list->real->real)
            ((poly_mul:(real)list->(real)list->(real)list)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((SUC:num->num) 0))
            (r:(real)list))
            ==> (poly:(real)list->real->real) (s:(real)list) (a:real) =
                (real_of_num:num->real)0 [58]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,42,46,57;
            ~ ~((poly:(real)list->real->real) (s:(real)list) =
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((SUC:num->num) 0))
                (r:(real)list)))
            ==> ~ ~((poly:(real)list->real->real) (s:(real)list)
                    (a:real) =
                    (real_of_num:num->real)0) [59]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC []),4,3,42,46,58;
            ~((poly:(real)list->real->real) (s:(real)list) (a:real) =
              (real_of_num:num->real)0)
            ==> ~((poly:(real)list->real->real) (s:(real)list) =
                  (poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   ((poly_exp:(real)list->num->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   ((SUC:num->num) 0))
                  (r:(real)list))) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),4,3,42,46,59;
            ~((poly:(real)list->real->real) (s:(real)list) =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((SUC:num->num) 0))
              (r:(real)list))) [61]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(poly s a = &0)")),4,3,42,46,45,60;
            (poly:(real)list->real->real)
            ((mulexp:num->(real)list->(real)list->(real)list) 0
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (s:(real)list)) =
            (poly:(real)list->real->real)
            ((poly_mul:(real)list->(real)list->(real)list)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((SUC:num->num) 0))
            (r:(real)list))
            ==> (F:bool) [62]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,42,46,45,61;
            !(n':num).
                ((poly:(real)list->real->real)
                 ((mulexp:num->(real)list->(real)list->(real)list)
                  (n':num)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (s:(real)list)) =
                 (poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  ((SUC:num->num) (n':num)))
                 (r:(real)list))
                 ==> (F:bool))
                ==> (poly:(real)list->real->real)
                    ((mulexp:num->(real)list->(real)list->(real)list)
                     ((SUC:num->num) (n':num))
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    (s:(real)list)) =
                    (poly:(real)list->real->real)
                    ((poly_mul:(real)list->(real)list->(real)list)
                     ((poly_exp:(real)list->num->(real)list)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     ((SUC:num->num) ((SUC:num->num) (n':num))))
                    (r:(real)list))
                ==> (F:bool) [63]
            proof
              let n' be num;
              assume (poly:(real)list->real->real)
                     ((mulexp:num->(real)list->(real)list->(real)list)
                      (n':num)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     (s:(real)list)) =
                     (poly:(real)list->real->real)
                     ((poly_mul:(real)list->(real)list->(real)list)
                      ((poly_exp:(real)list->num->(real)list)
                       [(real_neg:real->real) (a:real);
                        (real_of_num:num->real)1]
                      ((SUC:num->num) (n':num)))
                     (r:(real)list))
                     ==> (F:bool) [64];
              ~((real_add:real->real->real)
                ((real_neg:real->real) (a:real))
                ((real_mul:real->real->real)
                 ((real_add:real->real->real) (a:real)
                 ((real_of_num:num->real)1))
                ((real_add:real->real->real) ((real_of_num:num->real)1)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real) (a:real)
                 ((real_of_num:num->real)1))
                ((real_of_num:num->real)0)))) =
                (real_of_num:num->real)0) [65]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,3,42,46,45,64;
              (poly:(real)list->real->real)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
              ((real_add:real->real->real) (a:real)
              ((real_of_num:num->real)1)) =
              (poly:(real)list->real->real) []
              ((real_add:real->real->real) (a:real)
              ((real_of_num:num->real)1))
              ==> (F:bool) [66]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [poly]),4,3,42,46,45,64,65;
              ~(!(x:real).
                    (poly:(real)list->real->real)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                    (x:real) =
                    (poly:(real)list->real->real) [] (x:real)) [67]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "a + &1")))),4,3,42,46,45,64,66;
              ~((poly:(real)list->real->real)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1] =
                (poly:(real)list->real->real) []) [68]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),4,3,42,46,45,64,67;
              (F:bool) ==> (F:bool) [69]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC []),4,3,42,46,45,64;
              ~((poly:(real)list->real->real)
                ((mulexp:num->(real)list->(real)list->(real)list)
                 (n':num)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                (s:(real)list)) =
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((SUC:num->num) (n':num)))
                (r:(real)list))) [70]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),4,3,42,46,45,64,69;
              ~((poly:(real)list->real->real)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1] =
                (poly:(real)list->real->real) []) /\
              ~((poly:(real)list->real->real)
                ((mulexp:num->(real)list->(real)list->(real)list)
                 (n':num)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                (s:(real)list)) =
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((SUC:num->num) (n':num)))
                (r:(real)list))) [71]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,42,46,45,64,68,70;
              ~((poly:(real)list->real->real)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1] =
                (poly:(real)list->real->real) [] \/
                (poly:(real)list->real->real)
                ((mulexp:num->(real)list->(real)list->(real)list)
                 (n':num)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                (s:(real)list)) =
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((SUC:num->num) (n':num)))
                (r:(real)list))) [72]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DE_MORGAN_THM]),4,3,42,46,45,64,71;
              ~((poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                ((mulexp:num->(real)list->(real)list->(real)list)
                 (n':num)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                (s:(real)list))) =
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((SUC:num->num) (n':num))))
                (r:(real)list))) [73]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM POLY_MUL_ASSOC; POLY_MUL_LCANCEL]),4,3,42,46,45,64,72;
              ~((poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                ((mulexp:num->(real)list->(real)list->(real)list)
                 (n':num)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                (s:(real)list))) =
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((SUC:num->num) ((SUC:num->num) (n':num))))
                (r:(real)list))) [74]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [poly_exp]),4,3,42,46,45,64,73;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,42,46,45,64,74;
            !(n:num).
                (poly:(real)list->real->real)
                ((mulexp:num->(real)list->(real)list->(real)list)
                 (n:num)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                (s:(real)list)) =
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((SUC:num->num) (n:num)))
                (r:(real)list))
                ==> (F:bool) [75]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (INDUCT_TAC),4,3,42,46,45,62,63;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),4,3,42,46,45,75;
          ~(?(q:(real)list).
                (poly:(real)list->real->real)
                ((mulexp:num->(real)list->(real)list->(real)list)
                 (n:num)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                (s:(real)list)) =
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((SUC:num->num) (n:num)))
                (q:(real)list))) [76]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:real list") MP_TAC)),4,3,42,46,45,55;
          (?(q:(real)list).
               (poly:(real)list->real->real)
               ((mulexp:num->(real)list->(real)list->(real)list)
                (n:num)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               (s:(real)list)) =
               (poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                ((poly_exp:(real)list->num->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                (n:num))
               (q:(real)list))) /\
          ~(?(q:(real)list).
                (poly:(real)list->real->real)
                ((mulexp:num->(real)list->(real)list->(real)list)
                 (n:num)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                (s:(real)list)) =
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((SUC:num->num) (n:num)))
                (q:(real)list))) [77]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,42,46,45,54,76;
          (poly_divides:(real)list->(real)list->bool)
          ((poly_exp:(real)list->num->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (n:num))
          ((mulexp:num->(real)list->(real)list->(real)list) (n:num)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (s:(real)list)) /\
          ~(poly_divides:(real)list->(real)list->bool)
           ((poly_exp:(real)list->num->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           ((SUC:num->num) (n:num)))
           ((mulexp:num->(real)list->(real)list->(real)list) (n:num)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           (s:(real)list)) [78]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),4,3,42,46,45,77;
          (poly_divides:(real)list->(real)list->bool)
          ((poly_exp:(real)list->num->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (n:num))
          (p:(real)list) /\
          ~(poly_divides:(real)list->(real)list->bool)
           ((poly_exp:(real)list->num->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           ((SUC:num->num) (n:num)))
           (p:(real)list) [79]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,42,46,45,78;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n:num")),4,3,42,46,45,79;
        (?(n:num) (q:(real)list).
             (p:(real)list) =
             (mulexp:num->(real)list->(real)list->(real)list) (n:num)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (q:(real)list) /\
             ~((poly:(real)list->real->real) (q:(real)list) (a:real) =
               (real_of_num:num->real)0))
        ==> (?(n:num).
                 (poly_divides:(real)list->(real)list->bool)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (n:num))
                 (p:(real)list) /\
                 ~(poly_divides:(real)list->(real)list->bool)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  ((SUC:num->num) (n:num)))
                  (p:(real)list)) [80]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "n:num")
     (X_CHOOSE_THEN (parse_term "s:real list") STRIP_ASSUME_TAC))),4,3,42,44;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),4,3,42,80;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT GEN_TAC),4,3,42,43;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!d. !p. (LENGTH p = d) /\\ ~(poly p = poly [])\n           ==> ?n q. (p = mulexp (n:num) [--a; &1] q) /\\\n                     ~(poly q a = &0)")
  MP_TAC),4,3,40,41;
qed
  by MIZ3_HOL_BRANCHES [] 1 ((o) STRIP_ASSUME_TAC (prove_recursive_functions_exist num_RECURSION)
  (parse_term
     "(!p q. mulexp 0 p q = q) /\\\n     (!p q n. mulexp (SUC n) p q = p ** (mulexp n p q))")),2;
|miz}));;

let POLY_ORDER = Miz3_inline.prove
 (`!p a. ~(poly p = poly [])
         ==> ?!n. ([--a; &1] exp n) divides p /\
                      ~(([--a; &1] exp (SUC n)) divides p)`,
  ("@binding:Library/poly.ml:810:4:POLY_ORDER:0", {miz|!(p:(real)list) (a:real).
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) [])
    ==> (?!(n:num).
             (poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (n:num))
             (p:(real)list) /\
             ~(poly_divides:(real)list->(real)list->bool)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((SUC:num->num) (n:num)))
              (p:(real)list)) [1] by MESON_TAC [POLY_ORDER_EXISTS; POLY_EXP_DIVIDES; LE_SUC_LT; LT_CASES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of order.                                                      *)
(* ------------------------------------------------------------------------- *)

let order = new_definition
  `order a p = @n. ([--a; &1] exp n) divides p /\
                   ~(([--a; &1] exp (SUC n)) divides p)`;;

let ORDER = Miz3_inline.prove
 (`!p a n. ([--a; &1] exp n) divides p /\
           ~(([--a; &1] exp (SUC n)) divides p) <=>
           (n = order a p) /\
           ~(poly p = poly [])`,
  ("@binding:Library/poly.ml:824:4:ORDER:0", {miz|!(p:(real)list) (a:real) (n:num).
    ((poly_divides:(real)list->(real)list->bool)
     ((poly_exp:(real)list->num->(real)list)
      [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
     (n:num))
     (p:(real)list) /\
     ~(poly_divides:(real)list->(real)list->bool)
      ((poly_exp:(real)list->num->(real)list)
       [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
      ((SUC:num->num) (n:num)))
      (p:(real)list)) =
    ((n:num) = (order:real->(real)list->num) (a:real) (p:(real)list) /\
     ~((poly:(real)list->real->real) (p:(real)list) =
       (poly:(real)list->real->real) [])) [1]
proof
  !(n:num) (a:real) (p:(real)list).
      ((poly_divides:(real)list->(real)list->bool)
       ((poly_exp:(real)list->num->(real)list)
        [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
       (n:num))
       (p:(real)list) /\
       ~(poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        ((SUC:num->num) (n:num)))
        (p:(real)list)) =
      ((n:num) = (order:real->(real)list->num) (a:real) (p:(real)list) /\
       ~((poly:(real)list->real->real) (p:(real)list) =
         (poly:(real)list->real->real) [])) [2]
  proof
    let n be num;
    let a be real;
    let p be (real)list;
    ~(poly_divides:(real)list->(real)list->bool)
     ((poly_exp:(real)list->num->(real)list)
      [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
     ((SUC:num->num) (n:num)))
     (p:(real)list)
    ==> (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        (n:num))
        (p:(real)list)
    ==> (n:num) =
        (@(n:num).
             (poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (n:num))
             (p:(real)list) /\
             ~(poly_divides:(real)list->(real)list->bool)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((SUC:num->num) (n:num)))
              (p:(real)list)) /\
        ~((poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real) []) [3]
    proof
      assume ~(poly_divides:(real)list->(real)list->bool)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((SUC:num->num) (n:num)))
              (p:(real)list) [4];
      assume (poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (n:num))
             (p:(real)list) [5];
      (poly:(real)list->real->real) [] =
      (poly:(real)list->real->real)
      ((poly_mul:(real)list->(real)list->(real)list)
       ((poly_exp:(real)list->num->(real)list)
        [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
       ((SUC:num->num) (n:num)))
      []) [6]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; poly; REAL_MUL_RZERO]),5;
      ?(q:(real)list).
          (poly:(real)list->real->real) [] =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list)
           ((poly_exp:(real)list->num->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           ((SUC:num->num) (n:num)))
          (q:(real)list)) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "[]:real list")),5,6;
      (poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) []
      ==> (?(q:(real)list).
               (poly:(real)list->real->real) (p:(real)list) =
               (poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                ((poly_exp:(real)list->num->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                ((SUC:num->num) (n:num)))
               (q:(real)list))) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),5,7;
      ~ ~((poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real) [])
      ==> ~ ~(poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((SUC:num->num) (n:num)))
             (p:(real)list) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [divides]),5,8;
      ~(poly_divides:(real)list->(real)list->bool)
       ((poly_exp:(real)list->num->(real)list)
        [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
       ((SUC:num->num) (n:num)))
       (p:(real)list)
      ==> ~((poly:(real)list->real->real) (p:(real)list) =
            (poly:(real)list->real->real) []) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC CONTRAPOS_CONV),5,9;
      ~((poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real) []) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_neg)) concl)),5,4,10;
      ~((poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real) [])
      ==> (n:num) =
          (@(n:num).
               (poly_divides:(real)list->(real)list->bool)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               (n:num))
               (p:(real)list) /\
               ~(poly_divides:(real)list->(real)list->bool)
                ((poly_exp:(real)list->num->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                ((SUC:num->num) (n:num)))
                (p:(real)list)) /\
          ~((poly:(real)list->real->real) (p:(real)list) =
            (poly:(real)list->real->real) []) [12]
      proof
        assume ~((poly:(real)list->real->real) (p:(real)list) =
                 (poly:(real)list->real->real) []) [13];
        !(y:num).
            ((poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (y:num))
             (p:(real)list) /\
             ~(poly_divides:(real)list->(real)list->bool)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((SUC:num->num) (y:num)))
              (p:(real)list)) =
            (y:num) =
            (n:num) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [POLY_ORDER]),5,4,13;
        !(y:num).
            (\(n:num).
                 (poly_divides:(real)list->(real)list->bool)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (n:num))
                 (p:(real)list) /\
                 ~(poly_divides:(real)list->(real)list->bool)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  ((SUC:num->num) (n:num)))
                  (p:(real)list))
            (y:num) =
            (y:num) =
            (n:num) [15]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [])),5,4,13,14;
        (@(n:num).
             (poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (n:num))
             (p:(real)list) /\
             ~(poly_divides:(real)list->(real)list->bool)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((SUC:num->num) (n:num)))
              (p:(real)list)) =
        (n:num) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),5,4,13,15;
        (n:num) =
        (@(n:num).
             (poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (n:num))
             (p:(real)list) /\
             ~(poly_divides:(real)list->(real)list->bool)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((SUC:num->num) (n:num)))
              (p:(real)list)) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC SYM_CONV),5,4,13,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,13,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "~(poly p = poly [])") ASSUME_TAC),5,4,11,12;
    (poly_divides:(real)list->(real)list->bool)
    ((poly_exp:(real)list->num->(real)list)
     [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
    (n:num))
    (p:(real)list) /\
    ~(poly_divides:(real)list->(real)list->bool)
     ((poly_exp:(real)list->num->(real)list)
      [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
     ((SUC:num->num) (n:num)))
     (p:(real)list)
    ==> (n:num) =
        (@(n:num).
             (poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (n:num))
             (p:(real)list) /\
             ~(poly_divides:(real)list->(real)list->bool)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((SUC:num->num) (n:num)))
              (p:(real)list)) /\
        ~((poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real) []) [18]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) [])
    ==> (n:num) =
        (@(n:num).
             (poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (n:num))
             (p:(real)list) /\
             ~(poly_divides:(real)list->(real)list->bool)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((SUC:num->num) (n:num)))
              (p:(real)list))
    ==> (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        (n:num))
        (p:(real)list) /\
        ~(poly_divides:(real)list->(real)list->bool)
         ((poly_exp:(real)list->num->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         ((SUC:num->num) (n:num)))
         (p:(real)list) [19]
    proof
      assume ~((poly:(real)list->real->real) (p:(real)list) =
               (poly:(real)list->real->real) []) [20];
      assume (n:num) =
             (@(n:num).
                  (poly_divides:(real)list->(real)list->bool)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (n:num))
                  (p:(real)list) /\
                  ~(poly_divides:(real)list->(real)list->bool)
                   ((poly_exp:(real)list->num->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   ((SUC:num->num) (n:num)))
                   (p:(real)list)) [21];
      ?(n:num).
          (poly_divides:(real)list->(real)list->bool)
          ((poly_exp:(real)list->num->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (n:num))
          (p:(real)list) /\
          ~(poly_divides:(real)list->(real)list->bool)
           ((poly_exp:(real)list->num->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           ((SUC:num->num) (n:num)))
           (p:(real)list) [22]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [POLY_ORDER]),21,20;
      (poly_divides:(real)list->(real)list->bool)
      ((poly_exp:(real)list->num->(real)list)
       [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
      (@(n:num).
           (poly_divides:(real)list->(real)list->bool)
           ((poly_exp:(real)list->num->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           (n:num))
           (p:(real)list) /\
           ~(poly_divides:(real)list->(real)list->bool)
            ((poly_exp:(real)list->num->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            ((SUC:num->num) (n:num)))
            (p:(real)list)))
      (p:(real)list) /\
      ~(poly_divides:(real)list->(real)list->bool)
       ((poly_exp:(real)list->num->(real)list)
        [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
       ((SUC:num->num)
       (@(n:num).
            (poly_divides:(real)list->(real)list->bool)
            ((poly_exp:(real)list->num->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (n:num))
            (p:(real)list) /\
            ~(poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((SUC:num->num) (n:num)))
             (p:(real)list))))
       (p:(real)list) [23]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC SELECT_CONV),21,20,22;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_ASM_REWRITE_TAC []),21,20,23;
    (n:num) =
    (@(n:num).
         (poly_divides:(real)list->(real)list->bool)
         ((poly_exp:(real)list->num->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         (n:num))
         (p:(real)list) /\
         ~(poly_divides:(real)list->(real)list->bool)
          ((poly_exp:(real)list->num->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          ((SUC:num->num) (n:num)))
          (p:(real)list)) /\
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) [])
    ==> (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        (n:num))
        (p:(real)list) /\
        ~(poly_divides:(real)list->(real)list->bool)
         ((poly_exp:(real)list->num->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         ((SUC:num->num) (n:num)))
         (p:(real)list) [24] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),19;
    ((poly_divides:(real)list->(real)list->bool)
     ((poly_exp:(real)list->num->(real)list)
      [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
     (n:num))
     (p:(real)list) /\
     ~(poly_divides:(real)list->(real)list->bool)
      ((poly_exp:(real)list->num->(real)list)
       [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
      ((SUC:num->num) (n:num)))
      (p:(real)list)) =
    ((n:num) =
     (@(n:num).
          (poly_divides:(real)list->(real)list->bool)
          ((poly_exp:(real)list->num->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (n:num))
          (p:(real)list) /\
          ~(poly_divides:(real)list->(real)list->bool)
           ((poly_exp:(real)list->num->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           ((SUC:num->num) (n:num)))
           (p:(real)list)) /\
     ~((poly:(real)list->real->real) (p:(real)list) =
       (poly:(real)list->real->real) [])) [25]
      by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),18,24;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [order]),25;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let ORDER_THM = Miz3_inline.prove
 (`!p a. ~(poly p = poly [])
         ==> ([--a; &1] exp (order a p)) divides p /\
             ~(([--a; &1] exp (SUC(order a p))) divides p)`,
  ("@binding:Library/poly.ml:841:4:ORDER_THM:0", {miz|!(p:(real)list) (a:real).
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) [])
    ==> (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        ((order:real->(real)list->num) (a:real) (p:(real)list)))
        (p:(real)list) /\
        ~(poly_divides:(real)list->(real)list->bool)
         ((poly_exp:(real)list->num->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         ((SUC:num->num)
         ((order:real->(real)list->num) (a:real) (p:(real)list))))
         (p:(real)list) [1] by MESON_TAC [ORDER];
|miz}));;

let ORDER_UNIQUE = Miz3_inline.prove
 (`!p a n. ~(poly p = poly []) /\
           ([--a; &1] exp n) divides p /\
           ~(([--a; &1] exp (SUC n)) divides p)
           ==> (n = order a p)`,
  ("@binding:Library/poly.ml:847:4:ORDER_UNIQUE:0", {miz|!(p:(real)list) (a:real) (n:num).
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) []) /\
    (poly_divides:(real)list->(real)list->bool)
    ((poly_exp:(real)list->num->(real)list)
     [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
    (n:num))
    (p:(real)list) /\
    ~(poly_divides:(real)list->(real)list->bool)
     ((poly_exp:(real)list->num->(real)list)
      [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
     ((SUC:num->num) (n:num)))
     (p:(real)list)
    ==> (n:num) = (order:real->(real)list->num) (a:real) (p:(real)list) [1] by MESON_TAC [ORDER];
|miz}));;

let ORDER_POLY = Miz3_inline.prove
 (`!p q a. (poly p = poly q) ==> (order a p = order a q)`,
  ("@binding:Library/poly.ml:854:4:ORDER_POLY:0", {miz|!(p:(real)list) (q:(real)list) (a:real).
    (poly:(real)list->real->real) (p:(real)list) =
    (poly:(real)list->real->real) (q:(real)list)
    ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
        (order:real->(real)list->num) (a:real) (q:(real)list) [1]
proof
  let p q be (real)list;
  let a be real;
  assume (poly:(real)list->real->real) (p:(real)list) =
         (poly:(real)list->real->real) (q:(real)list) [2];
qed
  by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [order; divides; FUN_EQ_THM; POLY_MUL]),2;
|miz}));;

let ORDER_ROOT = Miz3_inline.prove
 (`!p a. (poly p a = &0) <=> (poly p = poly []) \/ ~(order a p = 0)`,
  ("@binding:Library/poly.ml:859:4:ORDER_ROOT:0", {miz|!(p:(real)list) (a:real).
    ((poly:(real)list->real->real) (p:(real)list) (a:real) =
     (real_of_num:num->real)0) =
    ((poly:(real)list->real->real) (p:(real)list) =
     (poly:(real)list->real->real) [] \/
     ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0)) [1]
proof
  !(a:real) (p:(real)list).
      ((poly:(real)list->real->real) (p:(real)list) (a:real) =
       (real_of_num:num->real)0) =
      ((poly:(real)list->real->real) (p:(real)list) =
       (poly:(real)list->real->real) [] \/
       ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0)) [2]
  proof
    let a be real;
    let p be (real)list;
    (poly:(real)list->real->real) (p:(real)list) =
    (poly:(real)list->real->real) []
    ==> ((poly:(real)list->real->real) (p:(real)list) (a:real) =
         (real_of_num:num->real)0) =
        ((poly:(real)list->real->real) (p:(real)list) =
         (poly:(real)list->real->real) [] \/
         ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0)) [3]
    proof
      assume (poly:(real)list->real->real) (p:(real)list) =
             (poly:(real)list->real->real) [] [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [poly]),4;
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) [])
    ==> ((poly:(real)list->real->real) (p:(real)list) (a:real) =
         (real_of_num:num->real)0) =
        ((poly:(real)list->real->real) (p:(real)list) =
         (poly:(real)list->real->real) [] \/
         ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0)) [5]
    proof
      assume ~((poly:(real)list->real->real) (p:(real)list) =
               (poly:(real)list->real->real) []) [6];
      (p:(real)list) = []
      ==> (p:(real)list) = [] \/
          (?(q:(real)list).
               (p:(real)list) =
               (poly_mul:(real)list->(real)list->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
               (q:(real)list))
      ==> ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0) [7]
      proof
        assume (p:(real)list) = [] [8];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),6,8;
      ~((p:(real)list) = [])
      ==> (p:(real)list) = [] \/
          (?(q:(real)list).
               (p:(real)list) =
               (poly_mul:(real)list->(real)list->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
               (q:(real)list))
      ==> ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0) [9]
      proof
        assume ~((p:(real)list) = []) [10];
        !(q:(real)list).
            ~((poly_mul:(real)list->(real)list->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
              (q:(real)list) =
              [])
            ==> ~((poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (q:(real)list)) =
                  (poly:(real)list->real->real) [])
            ==> ~((order:real->(real)list->num) (a:real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (q:(real)list)) =
                  0) [11]
        proof
          let q be (real)list;
          assume ~((poly_mul:(real)list->(real)list->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                   (q:(real)list) =
                   []) [12];
          assume ~((poly:(real)list->real->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   (q:(real)list)) =
                   (poly:(real)list->real->real) []) [13];
          (order:real->(real)list->num) (a:real)
          ((poly_mul:(real)list->(real)list->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (q:(real)list)) =
          0
          ==> (F:bool) [14]
          proof
            assume (order:real->(real)list->num) (a:real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   (q:(real)list)) =
                   0 [15];
            !(x:real).
                (real_mul:real->real->real)
                ((real_add:real->real->real)
                 ((real_neg:real->real) (a:real))
                ((real_mul:real->real->real) (x:real)
                ((real_add:real->real->real) ((real_of_num:num->real)1)
                ((real_mul:real->real->real) (x:real)
                ((real_of_num:num->real)0)))))
                ((poly:(real)list->real->real) (q:(real)list) (x:real)) =
                (real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_neg:real->real) (a:real))
                 ((real_mul:real->real->real) (x:real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_mul:real->real->real) (x:real)
                 ((real_of_num:num->real)0)))))
                ((real_add:real->real->real) ((real_of_num:num->real)1)
                ((real_mul:real->real->real) (x:real)
                ((real_of_num:num->real)0))))
                ((poly:(real)list->real->real) (q:(real)list) (x:real)) [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),13,12,15;
            (poly:(real)list->real->real)
            ((poly_mul:(real)list->(real)list->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (q:(real)list)) =
            (poly:(real)list->real->real)
            ((poly_mul:(real)list->(real)list->(real)list)
             ((poly_mul:(real)list->(real)list->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             [(real_of_num:num->real)1])
            (q:(real)list)) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; poly]),13,12,15,16;
            ?(q':(real)list).
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                (q:(real)list)) =
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 [(real_of_num:num->real)1])
                (q':(real)list)) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "q:real list")),13,12,15,17;
            (poly_divides:(real)list->(real)list->bool)
            ((poly_mul:(real)list->(real)list->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            [(real_of_num:num->real)1])
            ((poly_mul:(real)list->(real)list->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (q:(real)list)) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [divides]),13,12,15,18;
            ~(poly_divides:(real)list->(real)list->bool)
             [(real_of_num:num->real)1]
             ((poly_mul:(real)list->(real)list->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (q:(real)list)) \/
            (poly_divides:(real)list->(real)list->bool)
            ((poly_mul:(real)list->(real)list->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            [(real_of_num:num->real)1])
            ((poly_mul:(real)list->(real)list->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (q:(real)list)) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ2_TAC),13,12,15,19;
            (poly_divides:(real)list->(real)list->bool)
            ((poly_exp:(real)list->num->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            ((order:real->(real)list->num) (a:real)
            ((poly_mul:(real)list->(real)list->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (q:(real)list))))
            ((poly_mul:(real)list->(real)list->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (q:(real)list)) /\
            ~(poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((SUC:num->num)
             ((order:real->(real)list->num) (a:real)
             ((poly_mul:(real)list->(real)list->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (q:(real)list)))))
             ((poly_mul:(real)list->(real)list->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (q:(real)list))
            ==> (F:bool) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [poly_exp; DE_MORGAN_THM]),13,12,15,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "a:real"))) (MATCH_MP ORDER_THM))),13,12,15,21;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),13,12,14;
        (?(q:(real)list).
             (p:(real)list) =
             (poly_mul:(real)list->(real)list->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (q:(real)list))
        ==> ~((order:real->(real)list->num) (a:real) (p:(real)list) =
              0) [22]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:real list") SUBST_ALL_TAC)),6,10,11;
        (p:(real)list) = [] \/
        (?(q:(real)list).
             (p:(real)list) =
             (poly_mul:(real)list->(real)list->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (q:(real)list))
        ==> ~((order:real->(real)list->num) (a:real) (p:(real)list) =
              0) [23]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,10,22;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),6,10,23;
      (p:(real)list) = [] \/
      (?(q:(real)list).
           (p:(real)list) =
           (poly_mul:(real)list->(real)list->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           (q:(real)list))
      ==> ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0) [24]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p:real list = []")),6,7,9;
      (poly:(real)list->real->real) (p:(real)list) (a:real) =
      (real_of_num:num->real)0
      ==> ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0) [25]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (REWRITE_RULE [POLY_LINEAR_DIVIDES]))),6,24;
      ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0)
      ==> (poly:(real)list->real->real) (p:(real)list) (a:real) =
          (real_of_num:num->real)0 [26]
      proof
        assume ~((order:real->(real)list->num) (a:real) (p:(real)list) =
                 0) [27];
        ~(0 = 0)
        ==> (poly_divides:(real)list->(real)list->bool)
            ((poly_exp:(real)list->num->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            0)
            (p:(real)list) /\
            ~(poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((SUC:num->num) 0))
             (p:(real)list)
        ==> (poly:(real)list->real->real) (p:(real)list) (a:real) =
            (real_of_num:num->real)0 [28]
          by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [poly_exp; NOT_SUC]),6;
        !(n:num).
            (~((n:num) = 0)
             ==> (poly_divides:(real)list->(real)list->bool)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (n:num))
                 (p:(real)list) /\
                 ~(poly_divides:(real)list->(real)list->bool)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  ((SUC:num->num) (n:num)))
                  (p:(real)list)
             ==> (poly:(real)list->real->real) (p:(real)list) (a:real) =
                 (real_of_num:num->real)0)
            ==> ~((SUC:num->num) (n:num) = 0)
            ==> (poly_divides:(real)list->(real)list->bool)
                ((poly_exp:(real)list->num->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                ((SUC:num->num) (n:num)))
                (p:(real)list) /\
                ~(poly_divides:(real)list->(real)list->bool)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((SUC:num->num) ((SUC:num->num) (n:num))))
                 (p:(real)list)
            ==> (poly:(real)list->real->real) (p:(real)list) (a:real) =
                (real_of_num:num->real)0 [29]
        proof
          let n be num;
          assume ~((n:num) = 0)
                 ==> (poly_divides:(real)list->(real)list->bool)
                     ((poly_exp:(real)list->num->(real)list)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     (n:num))
                     (p:(real)list) /\
                     ~(poly_divides:(real)list->(real)list->bool)
                      ((poly_exp:(real)list->num->(real)list)
                       [(real_neg:real->real) (a:real);
                        (real_of_num:num->real)1]
                      ((SUC:num->num) (n:num)))
                      (p:(real)list)
                 ==> (poly:(real)list->real->real) (p:(real)list)
                     (a:real) =
                     (real_of_num:num->real)0 [30];
          !(s:(real)list).
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_mul:(real)list->(real)list->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               (n:num)))
              (s:(real)list))
              (a:real) =
              (real_of_num:num->real)0 [31]
          proof
            let s be (real)list;
            (real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_neg:real->real) (a:real))
             ((real_mul:real->real->real) (a:real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_mul:real->real->real) (a:real)
             ((real_of_num:num->real)0)))))
            ((poly:(real)list->real->real)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (n:num))
            (a:real)))
            ((poly:(real)list->real->real) (s:(real)list) (a:real)) =
            (real_of_num:num->real)0 [32]
              by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),6,30;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [POLY_MUL; poly]),6,30,32;
          (?(q:(real)list).
               (poly:(real)list->real->real) (p:(real)list) =
               (poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                ((poly_mul:(real)list->(real)list->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                ((poly_exp:(real)list->num->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                (n:num)))
               (q:(real)list)))
          ==> (poly:(real)list->real->real) (p:(real)list) (a:real) =
              (real_of_num:num->real)0 [33]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:real list") SUBST1_TAC)),6,30,31;
          (poly_divides:(real)list->(real)list->bool)
          ((poly_mul:(real)list->(real)list->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          ((poly_exp:(real)list->num->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (n:num)))
          (p:(real)list)
          ==> (poly:(real)list->real->real) (p:(real)list) (a:real) =
              (real_of_num:num->real)0 [34]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [divides]),6,30,33;
          (poly_divides:(real)list->(real)list->bool)
          ((poly_mul:(real)list->(real)list->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          ((poly_exp:(real)list->num->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (n:num)))
          (p:(real)list) /\
          ~(poly_divides:(real)list->(real)list->bool)
           ((poly_mul:(real)list->(real)list->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           ((poly_mul:(real)list->(real)list->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           ((poly_exp:(real)list->num->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           (n:num))))
           (p:(real)list)
          ==> (poly:(real)list->real->real) (p:(real)list) (a:real) =
              (real_of_num:num->real)0 [35]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT1)),6,30,34;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [poly_exp; NOT_SUC]),6,30,35;
        !(n:num).
            ~((n:num) = 0)
            ==> (poly_divides:(real)list->(real)list->bool)
                ((poly_exp:(real)list->num->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                (n:num))
                (p:(real)list) /\
                ~(poly_divides:(real)list->(real)list->bool)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((SUC:num->num) (n:num)))
                 (p:(real)list)
            ==> (poly:(real)list->real->real) (p:(real)list) (a:real) =
                (real_of_num:num->real)0 [36]
          by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),6,28,29;
        ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0)
        ==> (poly_divides:(real)list->(real)list->bool)
            ((poly_exp:(real)list->num->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            ((order:real->(real)list->num) (a:real) (p:(real)list)))
            (p:(real)list) /\
            ~(poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((SUC:num->num)
             ((order:real->(real)list->num) (a:real) (p:(real)list))))
             (p:(real)list)
        ==> (poly:(real)list->real->real) (p:(real)list) (a:real) =
            (real_of_num:num->real)0 [37]
          by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "order a p"), (parse_term "n:num"))),6,36;
        (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        ((order:real->(real)list->num) (a:real) (p:(real)list)))
        (p:(real)list) /\
        ~(poly_divides:(real)list->(real)list->bool)
         ((poly_exp:(real)list->num->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         ((SUC:num->num)
         ((order:real->(real)list->num) (a:real) (p:(real)list))))
         (p:(real)list)
        ==> (poly:(real)list->real->real) (p:(real)list) (a:real) =
            (real_of_num:num->real)0 [38]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~(order a p = 0)")),6,27,37;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "a:real"))) (MATCH_MP ORDER_THM))),6,27,38;
      ((poly:(real)list->real->real) (p:(real)list) (a:real) =
       (real_of_num:num->real)0) =
      ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0) [39]
        by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),6,25,26;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [poly]),6,39;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "poly p = poly []")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let ORDER_DIVIDES = Miz3_inline.prove
 (`!p a n. ([--a; &1] exp n) divides p <=>
           (poly p = poly []) \/ n <= order a p`,
  ("@binding:Library/poly.ml:880:4:ORDER_DIVIDES:0", {miz|!(p:(real)list) (a:real) (n:num).
    (poly_divides:(real)list->(real)list->bool)
    ((poly_exp:(real)list->num->(real)list)
     [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
    (n:num))
    (p:(real)list) =
    ((poly:(real)list->real->real) (p:(real)list) =
     (poly:(real)list->real->real) [] \/
     (n:num) <= (order:real->(real)list->num) (a:real) (p:(real)list)) [1]
proof
  !(n:num) (a:real) (p:(real)list).
      (poly_divides:(real)list->(real)list->bool)
      ((poly_exp:(real)list->num->(real)list)
       [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
      (n:num))
      (p:(real)list) =
      ((poly:(real)list->real->real) (p:(real)list) =
       (poly:(real)list->real->real) [] \/
       (n:num) <= (order:real->(real)list->num) (a:real) (p:(real)list)) [2]
  proof
    let n be num;
    let a be real;
    let p be (real)list;
    (poly:(real)list->real->real) (p:(real)list) =
    (poly:(real)list->real->real) []
    ==> (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        (n:num))
        (p:(real)list) =
        ((poly:(real)list->real->real) (p:(real)list) =
         (poly:(real)list->real->real) [] \/
         (n:num) <=
         (order:real->(real)list->num) (a:real) (p:(real)list)) [3]
    proof
      assume (poly:(real)list->real->real) (p:(real)list) =
             (poly:(real)list->real->real) [] [4];
      (poly:(real)list->real->real) [] =
      (poly:(real)list->real->real)
      ((poly_mul:(real)list->(real)list->(real)list)
       ((poly_exp:(real)list->num->(real)list)
        [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
       (n:num))
      []) [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; poly; REAL_MUL_RZERO]),4;
      ?(q:(real)list).
          (poly:(real)list->real->real) [] =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list)
           ((poly_exp:(real)list->num->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           (n:num))
          (q:(real)list)) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "[]:real list")),4,5;
      (poly_divides:(real)list->(real)list->bool)
      ((poly_exp:(real)list->num->(real)list)
       [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
      (n:num))
      (p:(real)list) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [divides]),4,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,7;
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) [])
    ==> (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        (n:num))
        (p:(real)list) =
        ((poly:(real)list->real->real) (p:(real)list) =
         (poly:(real)list->real->real) [] \/
         (n:num) <=
         (order:real->(real)list->num) (a:real) (p:(real)list)) [8]
    proof
      assume ~((poly:(real)list->real->real) (p:(real)list) =
               (poly:(real)list->real->real) []) [9];
      (poly_divides:(real)list->(real)list->bool)
      ((poly_exp:(real)list->num->(real)list)
       [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
      (n:num))
      (p:(real)list) =
      ((n:num) <=
       (order:real->(real)list->num) (a:real) (p:(real)list)) [10]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [ORDER_THM; POLY_EXP_DIVIDES; NOT_LE; LE_SUC_LT]),9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),9,10;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "poly p = poly []")),3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let ORDER_DECOMP = Miz3_inline.prove
 (`!p a. ~(poly p = poly [])
         ==> ?q. (poly p = poly (([--a; &1] exp (order a p)) ** q)) /\
                 ~([--a; &1] divides q)`,
  ("@binding:Library/poly.ml:889:4:ORDER_DECOMP:0", {miz|!(p:(real)list) (a:real).
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) [])
    ==> (?(q:(real)list).
             (poly:(real)list->real->real) (p:(real)list) =
             (poly:(real)list->real->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((order:real->(real)list->num) (a:real) (p:(real)list)))
             (q:(real)list)) /\
             ~(poly_divides:(real)list->(real)list->bool)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
              (q:(real)list)) [1]
proof
  let p be (real)list;
  let a be real;
  assume ~((poly:(real)list->real->real) (p:(real)list) =
           (poly:(real)list->real->real) []) [2];
  ~(poly_divides:(real)list->(real)list->bool)
   ((poly_exp:(real)list->num->(real)list)
    [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
   ((SUC:num->num)
   ((order:real->(real)list->num) (a:real) (p:(real)list))))
   (p:(real)list)
  ==> (poly_divides:(real)list->(real)list->bool)
      ((poly_exp:(real)list->num->(real)list)
       [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
      ((order:real->(real)list->num) (a:real) (p:(real)list)))
      (p:(real)list)
  ==> (?(q:(real)list).
           (poly:(real)list->real->real) (p:(real)list) =
           (poly:(real)list->real->real)
           ((poly_mul:(real)list->(real)list->(real)list)
            ((poly_exp:(real)list->num->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            ((order:real->(real)list->num) (a:real) (p:(real)list)))
           (q:(real)list)) /\
           ~(poly_divides:(real)list->(real)list->bool)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (q:(real)list)) [3]
  proof
    assume ~(poly_divides:(real)list->(real)list->bool)
            ((poly_exp:(real)list->num->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            ((SUC:num->num)
            ((order:real->(real)list->num) (a:real) (p:(real)list))))
            (p:(real)list) [4];
    !(q:(real)list).
        (poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real)
        ((poly_mul:(real)list->(real)list->(real)list)
         ((poly_exp:(real)list->num->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         ((order:real->(real)list->num) (a:real) (p:(real)list)))
        (q:(real)list))
        ==> (?(q:(real)list).
                 (poly:(real)list->real->real) (p:(real)list) =
                 (poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  ((order:real->(real)list->num) (a:real)
                  (p:(real)list)))
                 (q:(real)list)) /\
                 ~(poly_divides:(real)list->(real)list->bool)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                  (q:(real)list)) [5]
    proof
      let q be (real)list;
      assume (poly:(real)list->real->real) (p:(real)list) =
             (poly:(real)list->real->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((order:real->(real)list->num) (a:real) (p:(real)list)))
             (q:(real)list)) [6];
      !(r:(real)list).
          (poly:(real)list->real->real) (q:(real)list) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (r:(real)list))
          ==> (F:bool) [7]
      proof
        let r be (real)list;
        assume (poly:(real)list->real->real) (q:(real)list) =
               (poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               (r:(real)list)) [8];
        !(x:real).
            (real_mul:real->real->real)
            ((poly:(real)list->real->real)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((order:real->(real)list->num) (a:real) (p:(real)list)))
            (x:real))
            ((real_mul:real->real->real)
             ((poly:(real)list->real->real)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (x:real))
            ((poly:(real)list->real->real) (r:(real)list) (x:real))) =
            (real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((poly:(real)list->real->real)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (x:real))
            ((poly:(real)list->real->real)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((order:real->(real)list->num) (a:real) (p:(real)list)))
            (x:real)))
            ((poly:(real)list->real->real) (r:(real)list) (x:real)) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),2,6,8;
        (poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real)
        ((poly_mul:(real)list->(real)list->(real)list)
         ((poly_exp:(real)list->num->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         ((SUC:num->num)
         ((order:real->(real)list->num) (a:real) (p:(real)list))))
        (r:(real)list)) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [POLY_MUL; FUN_EQ_THM; poly_exp]),2,6,8,9;
        ?(q:(real)list).
            (poly:(real)list->real->real) (p:(real)list) =
            (poly:(real)list->real->real)
            ((poly_mul:(real)list->(real)list->(real)list)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((SUC:num->num)
             ((order:real->(real)list->num) (a:real) (p:(real)list))))
            (q:(real)list)) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "r:real list")),2,6,8,10;
        (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        ((SUC:num->num)
        ((order:real->(real)list->num) (a:real) (p:(real)list))))
        (p:(real)list) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [divides]),2,6,8,11;
        ~(poly_divides:(real)list->(real)list->bool)
         ((poly_exp:(real)list->num->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         ((SUC:num->num)
         ((order:real->(real)list->num) (a:real) (p:(real)list))))
         (p:(real)list)
        ==> (F:bool) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,8,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "~(poly_divides:(real)list->(real)list->bool)\n ((poly_exp:(real)list->num->(real)list)\n  [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n ((SUC:num->num) ((order:real->(real)list->num) (a:real) (p:(real)list))))\n (p:(real)list)")),2,4,6,8,13;
      ~(poly_divides:(real)list->(real)list->bool)
       [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
       (q:(real)list) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_TAC (parse_term "r: real list")) (REWRITE_RULE [divides]))),2,4,6,7;
      (poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real)
      ((poly_mul:(real)list->(real)list->(real)list)
       ((poly_exp:(real)list->num->(real)list)
        [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
       ((order:real->(real)list->num) (a:real) (p:(real)list)))
      (q:(real)list)) /\
      ~(poly_divides:(real)list->(real)list->bool)
       [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
       (q:(real)list) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),2,4,6,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "q:real list")),2,4,6,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_TAC (parse_term "q:real list")) (REWRITE_RULE [divides]))),2,4,5;
  (!(a:real).
       (poly_divides:(real)list->(real)list->bool)
       ((poly_exp:(real)list->num->(real)list)
        [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
       ((order:real->(real)list->num) (a:real) (p:(real)list)))
       (p:(real)list) /\
       ~(poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        ((SUC:num->num)
        ((order:real->(real)list->num) (a:real) (p:(real)list))))
        (p:(real)list))
  ==> (?(q:(real)list).
           (poly:(real)list->real->real) (p:(real)list) =
           (poly:(real)list->real->real)
           ((poly_mul:(real)list->(real)list->(real)list)
            ((poly_exp:(real)list->num->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            ((order:real->(real)list->num) (a:real) (p:(real)list)))
           (q:(real)list)) /\
           ~(poly_divides:(real)list->(real)list->bool)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (q:(real)list)) [16]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o) (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) (SPEC (parse_term "a:real")))),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP ORDER_THM))),2,16;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Important composition properties of orders.                               *)
(* ------------------------------------------------------------------------- *)

let ORDER_MUL = Miz3_inline.prove
 (`!a p q. ~(poly (p ** q) = poly []) ==>
           (order a (p ** q) = order a p + order a q)`,
  ("@binding:Library/poly.ml:908:4:ORDER_MUL:0", {miz|!(a:real) (p:(real)list) (q:(real)list).
    ~((poly:(real)list->real->real)
      ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
      (q:(real)list)) =
      (poly:(real)list->real->real) [])
    ==> (order:real->(real)list->num) (a:real)
        ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
        (q:(real)list)) =
        (order:real->(real)list->num) (a:real) (p:(real)list) +
        (order:real->(real)list->num) (a:real) (q:(real)list) [1]
proof
  !(p:(real)list) (q:(real)list) (a:real).
      ~((poly:(real)list->real->real)
        ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
        (q:(real)list)) =
        (poly:(real)list->real->real) [])
      ==> (order:real->(real)list->num) (a:real)
          ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
          (q:(real)list)) =
          (order:real->(real)list->num) (a:real) (p:(real)list) +
          (order:real->(real)list->num) (a:real) (q:(real)list) [2]
  proof
    let p q be (real)list;
    let a be real;
    ~((poly:(real)list->real->real)
      ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
      (q:(real)list)) =
      (poly:(real)list->real->real) [])
    ==> ~((poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
          (q:(real)list)) =
          (poly:(real)list->real->real) [])
    ==> (order:real->(real)list->num) (a:real)
        ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
        (q:(real)list)) =
        (order:real->(real)list->num) (a:real) (p:(real)list) +
        (order:real->(real)list->num) (a:real) (q:(real)list) [3]
    proof
      assume ~((poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                (p:(real)list)
               (q:(real)list)) =
               (poly:(real)list->real->real) []) [4];
      ~((poly:(real)list->real->real) (q:(real)list) =
        (poly:(real)list->real->real) [])
      ==> ~((poly:(real)list->real->real) (p:(real)list) =
            (poly:(real)list->real->real) [])
      ==> (order:real->(real)list->num) (a:real)
          ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
          (q:(real)list)) =
          (order:real->(real)list->num) (a:real) (p:(real)list) +
          (order:real->(real)list->num) (a:real) (q:(real)list) [5]
      proof
        assume ~((poly:(real)list->real->real) (q:(real)list) =
                 (poly:(real)list->real->real) []) [6];
        assume ~((poly:(real)list->real->real) (p:(real)list) =
                 (poly:(real)list->real->real) []) [7];
        !(r:(real)list).
            (poly:(real)list->real->real) (p:(real)list) =
            (poly:(real)list->real->real)
            ((poly_mul:(real)list->(real)list->(real)list)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((order:real->(real)list->num) (a:real) (p:(real)list)))
            (r:(real)list))
            ==> (poly_divides:(real)list->(real)list->bool)
                ((poly_exp:(real)list->num->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                ((order:real->(real)list->num) (a:real) (p:(real)list) +
                 (order:real->(real)list->num) (a:real) (q:(real)list)))
                ((poly_mul:(real)list->(real)list->(real)list)
                 (p:(real)list)
                (q:(real)list)) [8]
        proof
          let r be (real)list;
          assume (poly:(real)list->real->real) (p:(real)list) =
                 (poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  ((order:real->(real)list->num) (a:real)
                  (p:(real)list)))
                 (r:(real)list)) [9];
          !(s:(real)list).
              (poly:(real)list->real->real) (q:(real)list) =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((order:real->(real)list->num) (a:real) (q:(real)list)))
              (s:(real)list))
              ==> (poly_divides:(real)list->(real)list->bool)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  ((order:real->(real)list->num) (a:real)
                   (p:(real)list) +
                   (order:real->(real)list->num) (a:real)
                   (q:(real)list)))
                  ((poly_mul:(real)list->(real)list->(real)list)
                   (p:(real)list)
                  (q:(real)list)) [10]
          proof
            let s be (real)list;
            assume (poly:(real)list->real->real) (q:(real)list) =
                   (poly:(real)list->real->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    ((order:real->(real)list->num) (a:real)
                    (q:(real)list)))
                   (s:(real)list)) [11];
            !(x:real).
                (real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((poly:(real)list->real->real)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  ((order:real->(real)list->num) (a:real)
                  (p:(real)list)))
                 (x:real))
                ((poly:(real)list->real->real) (r:(real)list) (x:real)))
                ((real_mul:real->real->real)
                 ((poly:(real)list->real->real)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  ((order:real->(real)list->num) (a:real)
                  (q:(real)list)))
                 (x:real))
                ((poly:(real)list->real->real) (s:(real)list) (x:real))) =
                (real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((poly:(real)list->real->real)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  ((order:real->(real)list->num) (a:real)
                  (p:(real)list)))
                 (x:real))
                ((poly:(real)list->real->real)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((order:real->(real)list->num) (a:real)
                 (q:(real)list)))
                (x:real)))
                ((real_mul:real->real->real)
                 ((poly:(real)list->real->real) (s:(real)list)
                 (x:real))
                ((poly:(real)list->real->real) (r:(real)list) (x:real))) [12]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,7,6,9,11;
            !(x:real).
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 (p:(real)list)
                (q:(real)list))
                (x:real) =
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((order:real->(real)list->num) (a:real) (p:(real)list) +
                  (order:real->(real)list->num) (a:real) (q:(real)list)))
                ((poly_mul:(real)list->(real)list->(real)list)
                 (s:(real)list)
                (r:(real)list)))
                (x:real) [13]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [POLY_MUL; POLY_EXP_ADD]),4,7,6,9,11,12;
            ?(q':(real)list).
                !(x:real).
                    (poly:(real)list->real->real)
                    ((poly_mul:(real)list->(real)list->(real)list)
                     (p:(real)list)
                    (q:(real)list))
                    (x:real) =
                    (poly:(real)list->real->real)
                    ((poly_mul:(real)list->(real)list->(real)list)
                     ((poly_exp:(real)list->num->(real)list)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     ((order:real->(real)list->num) (a:real)
                      (p:(real)list) +
                      (order:real->(real)list->num) (a:real)
                      (q:(real)list)))
                    (q':(real)list))
                    (x:real) [14]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s ** r")),4,7,6,9,11,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides; FUN_EQ_THM]),4,7,6,9,11,14;
          (poly_divides:(real)list->(real)list->bool)
          ((poly_exp:(real)list->num->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          ((order:real->(real)list->num) (a:real) (q:(real)list)))
          (q:(real)list)
          ==> (poly_divides:(real)list->(real)list->bool)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((order:real->(real)list->num) (a:real) (p:(real)list) +
               (order:real->(real)list->num) (a:real) (q:(real)list)))
              ((poly_mul:(real)list->(real)list->(real)list)
               (p:(real)list)
              (q:(real)list)) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_TAC (parse_term "s: real list")) (REWRITE_RULE [divides]))),4,7,6,9,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (CONJUNCT1
     (SPEC (parse_term "a:real")
        (MATCH_MP ORDER_THM (ASSUME (parse_term "~(poly q = poly [])")))))),4,7,6,9,15;
        (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        ((order:real->(real)list->num) (a:real) (p:(real)list)))
        (p:(real)list)
        ==> (poly_divides:(real)list->(real)list->bool)
            ((poly_exp:(real)list->num->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            ((order:real->(real)list->num) (a:real) (p:(real)list) +
             (order:real->(real)list->num) (a:real) (q:(real)list)))
            ((poly_mul:(real)list->(real)list->(real)list)
             (p:(real)list)
            (q:(real)list)) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_TAC (parse_term "r: real list")) (REWRITE_RULE [divides]))),4,7,6,8;
        (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        ((order:real->(real)list->num) (a:real) (p:(real)list) +
         (order:real->(real)list->num) (a:real) (q:(real)list)))
        ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
        (q:(real)list)) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (CONJUNCT1
     (SPEC (parse_term "a:real")
        (MATCH_MP ORDER_THM (ASSUME (parse_term "~(poly p = poly [])")))))),4,7,6,16;
        !(r:(real)list).
            ~(poly_divides:(real)list->(real)list->bool)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (r:(real)list)
            ==> (poly:(real)list->real->real) (p:(real)list) =
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((order:real->(real)list->num) (a:real)
                 (p:(real)list)))
                (r:(real)list))
            ==> ~(poly_divides:(real)list->(real)list->bool)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((SUC:num->num)
                 ((order:real->(real)list->num) (a:real) (p:(real)list) +
                  (order:real->(real)list->num) (a:real) (q:(real)list))))
                 ((poly_mul:(real)list->(real)list->(real)list)
                  (p:(real)list)
                 (q:(real)list)) [18]
        proof
          let r be (real)list;
          assume ~(poly_divides:(real)list->(real)list->bool)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                  (r:(real)list) [19];
          assume (poly:(real)list->real->real) (p:(real)list) =
                 (poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  ((order:real->(real)list->num) (a:real)
                  (p:(real)list)))
                 (r:(real)list)) [20];
          !(s:(real)list).
              ~(poly_divides:(real)list->(real)list->bool)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
               (s:(real)list)
              ==> (poly:(real)list->real->real) (q:(real)list) =
                  (poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   ((poly_exp:(real)list->num->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   ((order:real->(real)list->num) (a:real)
                   (q:(real)list)))
                  (s:(real)list))
              ==> ~(poly_divides:(real)list->(real)list->bool)
                   ((poly_exp:(real)list->num->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   ((SUC:num->num)
                   ((order:real->(real)list->num) (a:real)
                    (p:(real)list) +
                    (order:real->(real)list->num) (a:real)
                    (q:(real)list))))
                   ((poly_mul:(real)list->(real)list->(real)list)
                    (p:(real)list)
                   (q:(real)list)) [21]
          proof
            let s be (real)list;
            assume ~(poly_divides:(real)list->(real)list->bool)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                    (s:(real)list) [22];
            assume (poly:(real)list->real->real) (q:(real)list) =
                   (poly:(real)list->real->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    ((order:real->(real)list->num) (a:real)
                    (q:(real)list)))
                   (s:(real)list)) [23];
            !(t:(real)list).
                (!(x:real).
                     (real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((poly:(real)list->real->real)
                       ((poly_exp:(real)list->num->(real)list)
                        [(real_neg:real->real) (a:real);
                         (real_of_num:num->real)1]
                       ((order:real->(real)list->num) (a:real)
                       (p:(real)list)))
                      (x:real))
                     ((poly:(real)list->real->real) (r:(real)list)
                     (x:real)))
                     ((real_mul:real->real->real)
                      ((poly:(real)list->real->real)
                       ((poly_exp:(real)list->num->(real)list)
                        [(real_neg:real->real) (a:real);
                         (real_of_num:num->real)1]
                       ((order:real->(real)list->num) (a:real)
                       (q:(real)list)))
                      (x:real))
                     ((poly:(real)list->real->real) (s:(real)list)
                     (x:real))) =
                     (real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((poly:(real)list->real->real)
                       [(real_neg:real->real) (a:real);
                        (real_of_num:num->real)1]
                      (x:real))
                     ((real_mul:real->real->real)
                      ((poly:(real)list->real->real)
                       ((poly_exp:(real)list->num->(real)list)
                        [(real_neg:real->real) (a:real);
                         (real_of_num:num->real)1]
                       ((order:real->(real)list->num) (a:real)
                       (p:(real)list)))
                      (x:real))
                     ((poly:(real)list->real->real)
                      ((poly_exp:(real)list->num->(real)list)
                       [(real_neg:real->real) (a:real);
                        (real_of_num:num->real)1]
                      ((order:real->(real)list->num) (a:real)
                      (q:(real)list)))
                     (x:real))))
                     ((poly:(real)list->real->real) (t:(real)list)
                     (x:real)))
                ==> (F:bool) [24]
            proof
              let t be (real)list;
              assume !(x:real).
                       (real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((poly:(real)list->real->real)
                         ((poly_exp:(real)list->num->(real)list)
                          [(real_neg:real->real) (a:real);
                           (real_of_num:num->real)1]
                         ((order:real->(real)list->num) (a:real)
                         (p:(real)list)))
                        (x:real))
                       ((poly:(real)list->real->real) (r:(real)list)
                       (x:real)))
                       ((real_mul:real->real->real)
                        ((poly:(real)list->real->real)
                         ((poly_exp:(real)list->num->(real)list)
                          [(real_neg:real->real) (a:real);
                           (real_of_num:num->real)1]
                         ((order:real->(real)list->num) (a:real)
                         (q:(real)list)))
                        (x:real))
                       ((poly:(real)list->real->real) (s:(real)list)
                       (x:real))) =
                       (real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((poly:(real)list->real->real)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1]
                        (x:real))
                       ((real_mul:real->real->real)
                        ((poly:(real)list->real->real)
                         ((poly_exp:(real)list->num->(real)list)
                          [(real_neg:real->real) (a:real);
                           (real_of_num:num->real)1]
                         ((order:real->(real)list->num) (a:real)
                         (p:(real)list)))
                        (x:real))
                       ((poly:(real)list->real->real)
                        ((poly_exp:(real)list->num->(real)list)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1]
                        ((order:real->(real)list->num) (a:real)
                        (q:(real)list)))
                       (x:real))))
                       ((poly:(real)list->real->real) (t:(real)list)
                       (x:real)) [25];
              (!(x:real).
                   (real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((poly:(real)list->real->real)
                     ((poly_exp:(real)list->num->(real)list)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     ((order:real->(real)list->num) (a:real)
                     (p:(real)list)))
                    (x:real))
                   ((poly:(real)list->real->real) (r:(real)list)
                   (x:real)))
                   ((real_mul:real->real->real)
                    ((poly:(real)list->real->real)
                     ((poly_exp:(real)list->num->(real)list)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     ((order:real->(real)list->num) (a:real)
                     (q:(real)list)))
                    (x:real))
                   ((poly:(real)list->real->real) (s:(real)list)
                   (x:real))) =
                   (real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((poly:(real)list->real->real)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    (x:real))
                   ((real_mul:real->real->real)
                    ((poly:(real)list->real->real)
                     ((poly_exp:(real)list->num->(real)list)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     ((order:real->(real)list->num) (a:real)
                     (p:(real)list)))
                    (x:real))
                   ((poly:(real)list->real->real)
                    ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    ((order:real->(real)list->num) (a:real)
                    (q:(real)list)))
                   (x:real))))
                   ((poly:(real)list->real->real) (t:(real)list)
                   (x:real)))
              ==> (!(x:real).
                       (real_mul:real->real->real)
                       ((poly:(real)list->real->real)
                        ((poly_exp:(real)list->num->(real)list)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1]
                        ((order:real->(real)list->num) (a:real)
                        (q:(real)list)))
                       (x:real))
                       ((real_mul:real->real->real)
                        ((poly:(real)list->real->real)
                         ((poly_exp:(real)list->num->(real)list)
                          [(real_neg:real->real) (a:real);
                           (real_of_num:num->real)1]
                         ((order:real->(real)list->num) (a:real)
                         (p:(real)list)))
                        (x:real))
                       ((real_mul:real->real->real)
                        ((poly:(real)list->real->real) (r:(real)list)
                        (x:real))
                       ((poly:(real)list->real->real) (s:(real)list)
                       (x:real)))) =
                       (real_mul:real->real->real)
                       ((poly:(real)list->real->real)
                        ((poly_exp:(real)list->num->(real)list)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1]
                        ((order:real->(real)list->num) (a:real)
                        (q:(real)list)))
                       (x:real))
                       ((real_mul:real->real->real)
                        ((poly:(real)list->real->real)
                         ((poly_exp:(real)list->num->(real)list)
                          [(real_neg:real->real) (a:real);
                           (real_of_num:num->real)1]
                         ((order:real->(real)list->num) (a:real)
                         (p:(real)list)))
                        (x:real))
                       ((real_mul:real->real->real)
                        ((poly:(real)list->real->real)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1]
                        (x:real))
                       ((poly:(real)list->real->real) (t:(real)list)
                       (x:real))))) [26]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_MUL_AC]),4,7,6,20,19,23,22;
              !(x:real).
                  (real_mul:real->real->real)
                  ((poly:(real)list->real->real)
                   ((poly_exp:(real)list->num->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   ((order:real->(real)list->num) (a:real)
                   (q:(real)list)))
                  (x:real))
                  ((real_mul:real->real->real)
                   ((poly:(real)list->real->real)
                    ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    ((order:real->(real)list->num) (a:real)
                    (p:(real)list)))
                   (x:real))
                  ((real_mul:real->real->real)
                   ((poly:(real)list->real->real) (r:(real)list)
                   (x:real))
                  ((poly:(real)list->real->real) (s:(real)list)
                  (x:real)))) =
                  (real_mul:real->real->real)
                  ((poly:(real)list->real->real)
                   ((poly_exp:(real)list->num->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   ((order:real->(real)list->num) (a:real)
                   (q:(real)list)))
                  (x:real))
                  ((real_mul:real->real->real)
                   ((poly:(real)list->real->real)
                    ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    ((order:real->(real)list->num) (a:real)
                    (p:(real)list)))
                   (x:real))
                  ((real_mul:real->real->real)
                   ((poly:(real)list->real->real)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   (x:real))
                  ((poly:(real)list->real->real) (t:(real)list)
                  (x:real)))) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_forall)) concl)),4,7,6,20,19,23,22,25,26;
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((order:real->(real)list->num) (a:real) (q:(real)list)))
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((order:real->(real)list->num) (a:real) (p:(real)list)))
              ((poly_mul:(real)list->(real)list->(real)list)
               (r:(real)list)
              (s:(real)list)))) =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((order:real->(real)list->num) (a:real) (q:(real)list)))
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((order:real->(real)list->num) (a:real) (p:(real)list)))
              ((poly_mul:(real)list->(real)list->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              (t:(real)list)))) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; POLY_ADD]),4,7,6,20,19,23,22,25,27;
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((order:real->(real)list->num) (a:real) (q:(real)list)))
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((order:real->(real)list->num) (a:real) (p:(real)list)))
              ((poly_mul:(real)list->(real)list->(real)list)
               (r:(real)list)
              (s:(real)list)))) =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((order:real->(real)list->num) (a:real) (q:(real)list)))
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((order:real->(real)list->num) (a:real) (p:(real)list)))
              ((poly_mul:(real)list->(real)list->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              (t:(real)list))))
              ==> (poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   ((poly_exp:(real)list->num->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   ((order:real->(real)list->num) (a:real)
                   (p:(real)list)))
                  ((poly_mul:(real)list->(real)list->(real)list)
                   (r:(real)list)
                  (s:(real)list))) =
                  (poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   ((poly_exp:(real)list->num->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   ((order:real->(real)list->num) (a:real)
                   (p:(real)list)))
                  ((poly_mul:(real)list->(real)list->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (t:(real)list))) [29]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [POLY_MUL_LCANCEL; POLY_EXP_PRIME_EQ_0]),4,7,6,20,19,23,22,25;
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((order:real->(real)list->num) (a:real) (p:(real)list)))
              ((poly_mul:(real)list->(real)list->(real)list)
               (r:(real)list)
              (s:(real)list))) =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((order:real->(real)list->num) (a:real) (p:(real)list)))
              ((poly_mul:(real)list->(real)list->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              (t:(real)list))) [30] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(poly:(real)list->real->real)\n((poly_mul:(real)list->(real)list->(real)list)\n ((poly_exp:(real)list->num->(real)list)\n  [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n ((order:real->(real)list->num) (a:real) (q:(real)list)))\n((poly_mul:(real)list->(real)list->(real)list)\n ((poly_exp:(real)list->num->(real)list)\n  [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n ((order:real->(real)list->num) (a:real) (p:(real)list)))\n((poly_mul:(real)list->(real)list->(real)list) (r:(real)list) (s:(real)list)))) =\n(poly:(real)list->real->real)\n((poly_mul:(real)list->(real)list->(real)list)\n ((poly_exp:(real)list->num->(real)list)\n  [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n ((order:real->(real)list->num) (a:real) (q:(real)list)))\n((poly_mul:(real)list->(real)list->(real)list)\n ((poly_exp:(real)list->num->(real)list)\n  [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n ((order:real->(real)list->num) (a:real) (p:(real)list)))\n((poly_mul:(real)list->(real)list->(real)list)\n [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n(t:(real)list))))")
  MP_TAC),4,7,6,20,19,23,22,25,28,29;
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((order:real->(real)list->num) (a:real) (p:(real)list)))
              ((poly_mul:(real)list->(real)list->(real)list)
               (r:(real)list)
              (s:(real)list))) =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((order:real->(real)list->num) (a:real) (p:(real)list)))
              ((poly_mul:(real)list->(real)list->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              (t:(real)list)))
              ==> (poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   (r:(real)list)
                  (s:(real)list)) =
                  (poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (t:(real)list)) [31]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [POLY_MUL_LCANCEL; POLY_EXP_PRIME_EQ_0]),4,7,6,20,19,23,22,25;
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               (r:(real)list)
              (s:(real)list)) =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              (t:(real)list)) [32] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(poly:(real)list->real->real)\n((poly_mul:(real)list->(real)list->(real)list)\n ((poly_exp:(real)list->num->(real)list)\n  [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n ((order:real->(real)list->num) (a:real) (p:(real)list)))\n((poly_mul:(real)list->(real)list->(real)list) (r:(real)list) (s:(real)list))) =\n(poly:(real)list->real->real)\n((poly_mul:(real)list->(real)list->(real)list)\n ((poly_exp:(real)list->num->(real)list)\n  [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n ((order:real->(real)list->num) (a:real) (p:(real)list)))\n((poly_mul:(real)list->(real)list->(real)list)\n [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n(t:(real)list)))")
  MP_TAC),4,7,6,20,19,23,22,25,30,31;
              ?(q:(real)list).
                  (poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   (r:(real)list)
                  (s:(real)list)) =
                  (poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (q:(real)list)) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "t:real list")),4,7,6,20,19,23,22,25,32;
              (poly_divides:(real)list->(real)list->bool)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
              ((poly_mul:(real)list->(real)list->(real)list)
               (r:(real)list)
              (s:(real)list)) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),4,7,6,20,19,23,22,25,33;
              (poly_divides:(real)list->(real)list->bool)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
              ((poly_mul:(real)list->(real)list->(real)list)
               (r:(real)list)
              (s:(real)list))
              ==> (F:bool) [35]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [POLY_PRIMES]),4,7,6,20,19,23,22,25;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(poly_divides:(real)list->(real)list->bool)\n[(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n((poly_mul:(real)list->(real)list->(real)list) (r:(real)list) (s:(real)list))")
  MP_TAC),4,7,6,20,19,23,22,25,34,35;
            ~(?(q':(real)list).
                  !(x:real).
                      (real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((poly:(real)list->real->real)
                        ((poly_exp:(real)list->num->(real)list)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1]
                        ((order:real->(real)list->num) (a:real)
                        (p:(real)list)))
                       (x:real))
                      ((poly:(real)list->real->real) (r:(real)list)
                      (x:real)))
                      ((real_mul:real->real->real)
                       ((poly:(real)list->real->real)
                        ((poly_exp:(real)list->num->(real)list)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1]
                        ((order:real->(real)list->num) (a:real)
                        (q:(real)list)))
                       (x:real))
                      ((poly:(real)list->real->real) (s:(real)list)
                      (x:real))) =
                      (real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((poly:(real)list->real->real)
                        [(real_neg:real->real) (a:real);
                         (real_of_num:num->real)1]
                       (x:real))
                      ((real_mul:real->real->real)
                       ((poly:(real)list->real->real)
                        ((poly_exp:(real)list->num->(real)list)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1]
                        ((order:real->(real)list->num) (a:real)
                        (p:(real)list)))
                       (x:real))
                      ((poly:(real)list->real->real)
                       ((poly_exp:(real)list->num->(real)list)
                        [(real_neg:real->real) (a:real);
                         (real_of_num:num->real)1]
                       ((order:real->(real)list->num) (a:real)
                       (q:(real)list)))
                      (x:real))))
                      ((poly:(real)list->real->real) (q':(real)list)
                      (x:real))) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:real list") STRIP_ASSUME_TAC)),4,7,6,20,19,23,22,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [divides; FUN_EQ_THM; POLY_EXP_ADD; POLY_MUL; poly_exp]),4,7,6,20,19,23,22,36;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_CHOOSE_THEN (parse_term "s: real list") STRIP_ASSUME_TAC
  (SPEC (parse_term "a:real")
     (MATCH_MP ORDER_DECOMP (ASSUME (parse_term "~(poly q = poly [])"))))),4,7,6,20,19,21;
        ~(poly_divides:(real)list->(real)list->bool)
         ((poly_exp:(real)list->num->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         ((SUC:num->num)
         ((order:real->(real)list->num) (a:real) (p:(real)list) +
          (order:real->(real)list->num) (a:real) (q:(real)list))))
         ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
         (q:(real)list)) [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_CHOOSE_THEN (parse_term "r: real list") STRIP_ASSUME_TAC
  (SPEC (parse_term "a:real")
     (MATCH_MP ORDER_DECOMP (ASSUME (parse_term "~(poly p = poly [])"))))),4,7,6,18;
        (poly_divides:(real)list->(real)list->bool)
        ((poly_exp:(real)list->num->(real)list)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
        ((order:real->(real)list->num) (a:real) (p:(real)list) +
         (order:real->(real)list->num) (a:real) (q:(real)list)))
        ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
        (q:(real)list)) /\
        ~(poly_divides:(real)list->(real)list->bool)
         ((poly_exp:(real)list->num->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         ((SUC:num->num)
         ((order:real->(real)list->num) (a:real) (p:(real)list) +
          (order:real->(real)list->num) (a:real) (q:(real)list))))
         ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
         (q:(real)list)) [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,7,6,17,37;
        (order:real->(real)list->num) (a:real) (p:(real)list) +
        (order:real->(real)list->num) (a:real) (q:(real)list) =
        (order:real->(real)list->num) (a:real)
        ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
        (q:(real)list)) /\
        ~((poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
          (q:(real)list)) =
          (poly:(real)list->real->real) []) [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM ORDER]),4,7,6,38;
        (order:real->(real)list->num) (a:real) (p:(real)list) +
        (order:real->(real)list->num) (a:real) (q:(real)list) =
        (order:real->(real)list->num) (a:real)
        ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
        (q:(real)list)) /\
        ~((poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
          (q:(real)list)) =
          (poly:(real)list->real->real) [])
        ==> (order:real->(real)list->num) (a:real)
            ((poly_mul:(real)list->(real)list->(real)list)
             (p:(real)list)
            (q:(real)list)) =
            (order:real->(real)list->num) (a:real) (p:(real)list) +
            (order:real->(real)list->num) (a:real) (q:(real)list) [40]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),4,7,6;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(order a p + order a q = order a (p ** q)) /\\\n                ~(poly (p ** q) = poly [])")
  MP_TAC),4,7,6,39,40;
      ~((poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real) []) /\
      ~((poly:(real)list->real->real) (q:(real)list) =
        (poly:(real)list->real->real) [])
      ==> (order:real->(real)list->num) (a:real)
          ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
          (q:(real)list)) =
          (order:real->(real)list->num) (a:real) (p:(real)list) +
          (order:real->(real)list->num) (a:real) (q:(real)list) [41]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [POLY_ENTIRE; DE_MORGAN_THM]),4,41;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (MP_TAC th))),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let ORDER_DIFF = Miz3_inline.prove
 (`!p a. ~(poly (diff p) = poly []) /\
         ~(order a p = 0)
         ==> (order a p = SUC (order a (diff p)))`,
  ("@binding:Library/poly.ml:950:4:ORDER_DIFF:0", {miz|!(p:(real)list) (a:real).
    ~((poly:(real)list->real->real)
      ((poly_diff:(real)list->(real)list) (p:(real)list)) =
      (poly:(real)list->real->real) []) /\
    ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0)
    ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
        (SUC:num->num)
        ((order:real->(real)list->num) (a:real)
        ((poly_diff:(real)list->(real)list) (p:(real)list))) [1]
proof
  !(a:real) (p:(real)list).
      ~((poly:(real)list->real->real)
        ((poly_diff:(real)list->(real)list) (p:(real)list)) =
        (poly:(real)list->real->real) []) /\
      ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0)
      ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
          (SUC:num->num)
          ((order:real->(real)list->num) (a:real)
          ((poly_diff:(real)list->(real)list) (p:(real)list))) [2]
  proof
    let a be real;
    let p be (real)list;
    ~((poly:(real)list->real->real)
      ((poly_diff:(real)list->(real)list) (p:(real)list)) =
      (poly:(real)list->real->real) [])
    ==> ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0)
    ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
        (SUC:num->num)
        ((order:real->(real)list->num) (a:real)
        ((poly_diff:(real)list->(real)list) (p:(real)list))) [3]
    proof
      assume ~((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list)) =
               (poly:(real)list->real->real) []) [4];
      ~((poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real) []) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [POLY_DIFF_ZERO]),4;
      !(q:(real)list).
          (poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list)
           ((poly_exp:(real)list->num->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           ((order:real->(real)list->num) (a:real) (p:(real)list)))
          (q:(real)list)) /\
          ~(poly_divides:(real)list->(real)list->bool)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           (q:(real)list)
          ==> ~((order:real->(real)list->num) (a:real) (p:(real)list) =
                0)
          ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
              (SUC:num->num)
              ((order:real->(real)list->num) (a:real)
              ((poly_diff:(real)list->(real)list) (p:(real)list))) [6]
      proof
        let q be (real)list;
        (poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real)
        ((poly_mul:(real)list->(real)list->(real)list)
         ((poly_exp:(real)list->num->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         0)
        (q:(real)list)) /\
        ~(poly_divides:(real)list->(real)list->bool)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         (q:(real)list)
        ==> ~(0 = 0)
        ==> 0 =
            (SUC:num->num)
            ((order:real->(real)list->num) (a:real)
            ((poly_diff:(real)list->(real)list) (p:(real)list))) [7]
          by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [NOT_SUC; SUC_INJ]),4;
        !(n:num).
            ((poly:(real)list->real->real) (p:(real)list) =
             (poly:(real)list->real->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              (n:num))
             (q:(real)list)) /\
             ~(poly_divides:(real)list->(real)list->bool)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
              (q:(real)list)
             ==> ~((n:num) = 0)
             ==> (n:num) =
                 (SUC:num->num)
                 ((order:real->(real)list->num) (a:real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))))
            ==> (poly:(real)list->real->real) (p:(real)list) =
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((SUC:num->num) (n:num)))
                (q:(real)list)) /\
                ~(poly_divides:(real)list->(real)list->bool)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                 (q:(real)list)
            ==> ~((SUC:num->num) (n:num) = 0)
            ==> (SUC:num->num) (n:num) =
                (SUC:num->num)
                ((order:real->(real)list->num) (a:real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))) [8]
        proof
          let n be num;
          assume (poly:(real)list->real->real) (p:(real)list) =
                 (poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (n:num))
                 (q:(real)list)) /\
                 ~(poly_divides:(real)list->(real)list->bool)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                  (q:(real)list)
                 ==> ~((n:num) = 0)
                 ==> (n:num) =
                     (SUC:num->num)
                     ((order:real->(real)list->num) (a:real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))) [9];
          ~(poly_divides:(real)list->(real)list->bool)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           (q:(real)list)
          ==> (poly:(real)list->real->real) (p:(real)list) =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((SUC:num->num) (n:num)))
              (q:(real)list))
          ==> (n:num) =
              (order:real->(real)list->num) (a:real)
              ((poly_diff:(real)list->(real)list) (p:(real)list)) [10]
          proof
            assume ~(poly_divides:(real)list->(real)list->bool)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                    (q:(real)list) [11];
            assume (poly:(real)list->real->real) (p:(real)list) =
                   (poly:(real)list->real->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    ((SUC:num->num) (n:num)))
                   (q:(real)list)) [12];
            !(r:(real)list).
                (poly_divides:(real)list->(real)list->bool)
                (r:(real)list)
                ((poly_diff:(real)list->(real)list) (p:(real)list)) =
                (poly_divides:(real)list->(real)list->bool)
                (r:(real)list)
                ((poly_diff:(real)list->(real)list)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((SUC:num->num) (n:num)))
                (q:(real)list))) [13]
            proof
              let r be (real)list;
              (?(q:(real)list).
                   (poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list)) =
                   (poly:(real)list->real->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    (r:(real)list)
                   (q:(real)list))) =
              (?(q':(real)list).
                   (poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    ((SUC:num->num) (n:num)))
                   (q:(real)list))) =
                   (poly:(real)list->real->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    (r:(real)list)
                   (q':(real)list))) [14]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP POLY_DIFF_WELLDEF th])),4,9,12,11;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [divides]),4,9,12,11,14;
            !(x:real).
                (real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((poly:(real)list->real->real)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (x:real))
                 ((poly:(real)list->real->real)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (n:num))
                 (x:real)))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (q:(real)list))
                (x:real)))
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)((SUC:num->num) (n:num)))
                 ((poly:(real)list->real->real)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (n:num))
                 (x:real)))
                ((poly:(real)list->real->real) (q:(real)list) (x:real))) =
                (real_mul:real->real->real)
                ((poly:(real)list->real->real)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (n:num))
                (x:real))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((poly:(real)list->real->real)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (x:real))
                 ((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (q:(real)list))
                 (x:real)))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)((SUC:num->num) (n:num)))
                ((poly:(real)list->real->real) (q:(real)list) (x:real)))) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),4,9,12,11;
            !(x:real).
                (real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((poly:(real)list->real->real)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  ((SUC:num->num) (n:num)))
                 (x:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (q:(real)list))
                (x:real)))
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)((SUC:num->num) (n:num)))
                 ((poly:(real)list->real->real)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (n:num))
                 (x:real)))
                ((poly:(real)list->real->real) (q:(real)list) (x:real))) =
                (real_mul:real->real->real)
                ((poly:(real)list->real->real)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (n:num))
                (x:real))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((poly:(real)list->real->real)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (x:real))
                 ((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (q:(real)list))
                 (x:real)))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)((SUC:num->num) (n:num)))
                ((poly:(real)list->real->real) (q:(real)list) (x:real)))) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [poly_exp; POLY_MUL]),4,9,12,11,15;
            !(x:real).
                (poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((SUC:num->num) (n:num)))
                (q:(real)list)))
                (x:real) =
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (n:num))
                ((poly_add:(real)list->(real)list->(real)list)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((poly_diff:(real)list->(real)list) (q:(real)list)))
                ((poly_cmul:real->(real)list->(real)list)
                 ((real_of_num:num->real)((SUC:num->num) (n:num)))
                (q:(real)list))))
                (x:real) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [POLY_DIFF_MUL; POLY_DIFF_EXP_PRIME; POLY_ADD; POLY_MUL; POLY_CMUL]),4,9,12,11,16;
            ?(q':(real)list).
                !(x:real).
                    (poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list)
                    ((poly_mul:(real)list->(real)list->(real)list)
                     ((poly_exp:(real)list->num->(real)list)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     ((SUC:num->num) (n:num)))
                    (q:(real)list)))
                    (x:real) =
                    (poly:(real)list->real->real)
                    ((poly_mul:(real)list->(real)list->(real)list)
                     ((poly_exp:(real)list->num->(real)list)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     (n:num))
                    (q':(real)list))
                    (x:real) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(poly_add:(real)list->(real)list->(real)list)\n((poly_mul:(real)list->(real)list->(real)list)\n [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n((poly_diff:(real)list->(real)list) (q:(real)list)))\n((poly_cmul:real->(real)list->(real)list)\n ((real_of_num:num->real)((SUC:num->num) (n:num)))\n(q:(real)list))")),4,9,12,11,17;
            (poly_divides:(real)list->(real)list->bool)
            ((poly_exp:(real)list->num->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (n:num))
            ((poly_diff:(real)list->(real)list)
            ((poly_mul:(real)list->(real)list->(real)list)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((SUC:num->num) (n:num)))
            (q:(real)list))) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [divides; FUN_EQ_THM]),4,9,12,11,18;
            !(r:(real)list).
                (!(x:real).
                     (real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((poly:(real)list->real->real)
                       ((poly_exp:(real)list->num->(real)list)
                        [(real_neg:real->real) (a:real);
                         (real_of_num:num->real)1]
                       ((SUC:num->num) (n:num)))
                      (x:real))
                     ((poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (q:(real)list))
                     (x:real)))
                     ((real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)((SUC:num->num) (n:num)))
                      ((poly:(real)list->real->real)
                       ((poly_exp:(real)list->num->(real)list)
                        [(real_neg:real->real) (a:real);
                         (real_of_num:num->real)1]
                       (n:num))
                      (x:real)))
                     ((poly:(real)list->real->real) (q:(real)list)
                     (x:real))) =
                     (real_mul:real->real->real)
                     ((poly:(real)list->real->real)
                      ((poly_exp:(real)list->num->(real)list)
                       [(real_neg:real->real) (a:real);
                        (real_of_num:num->real)1]
                      ((SUC:num->num) (n:num)))
                     (x:real))
                     ((poly:(real)list->real->real) (r:(real)list)
                     (x:real)))
                ==> (F:bool) [20]
            proof
              let r be (real)list;
              assume !(x:real).
                     (real_add:real->real->real)
                     ((real_mul:real->real->real)
                     ((poly:(real)list->real->real)
                     ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                     ((SUC:num->num) (n:num)))
                     (x:real))
                     ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list) (q:(real)list))
                     (x:real)))
                     ((real_mul:real->real->real)
                     ((real_mul:real->real->real)
                     ((real_of_num:num->real)((SUC:num->num) (n:num)))
                     ((poly:(real)list->real->real)
                     ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                     (n:num))
                     (x:real)))
                     ((poly:(real)list->real->real) (q:(real)list) (x:real))) =
                     (real_mul:real->real->real)
                     ((poly:(real)list->real->real)
                     ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                     ((SUC:num->num) (n:num)))
                     (x:real))
                     ((poly:(real)list->real->real) (r:(real)list) (x:real)) [21];
              !(x:real).
                  (poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   ((poly_exp:(real)list->num->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   (n:num))
                  (q:(real)list))
                  (x:real) =
                  (poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   ((poly_exp:(real)list->num->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   (n:num))
                  ((poly_mul:(real)list->(real)list->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  ((poly_cmul:real->(real)list->(real)list)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)((SUC:num->num) (n:num))))
                  ((poly_add:(real)list->(real)list->(real)list)
                   (r:(real)list)
                  ((poly_neg:(real)list->(real)list)
                  ((poly_diff:(real)list->(real)list) (q:(real)list)))))))
                  (x:real) [22]
              proof
                let x be real;
                !(a:real) (b:real).
                    (real_mul:real->real->real)
                    ((real_of_num:num->real)((SUC:num->num) (n:num)))
                    (a:real) =
                    (real_mul:real->real->real)
                    ((real_of_num:num->real)((SUC:num->num) (n:num)))
                    (b:real)
                    ==> (a:real) = (b:real) [23]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [REAL_EQ_MUL_LCANCEL; REAL_OF_NUM_EQ; NOT_SUC]),4,9,12,21;
                !(a':real) (b:real) (c:real).
                    (real_mul:real->real->real)
                    ((real_of_num:num->real)((SUC:num->num) (n:num)))
                    ((real_mul:real->real->real) (a':real)
                    ((real_mul:real->real->real) (b:real)
                    ((real_mul:real->real->real)
                     ((real_inv:real->real)
                     ((real_of_num:num->real)((SUC:num->num) (n:num))))
                    (c:real)))) =
                    (real_mul:real->real->real) (a':real)
                    ((real_mul:real->real->real) (b:real) (c:real)) [24]
                proof
                  let a' b c be real;
                  ~((real_of_num:num->real)((SUC:num->num) (n:num)) =
                    (real_of_num:num->real)0) [25]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [REAL_OF_NUM_EQ; NOT_SUC]),4,9,12,21;
                  (real_mul:real->real->real)
                  ((real_of_num:num->real)((SUC:num->num) (n:num)))
                  ((real_inv:real->real)
                  ((real_of_num:num->real)((SUC:num->num) (n:num)))) =
                  (real_of_num:num->real)1 [26]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_MUL_RINV),4,9,12,21,25;
                  (real_mul:real->real->real) (c:real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)((SUC:num->num) (n:num)))
                  ((real_inv:real->real)
                  ((real_of_num:num->real)((SUC:num->num) (n:num))))) =
                  (real_mul:real->real->real) (c:real)
                  ((real_of_num:num->real)1) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),4,9,12,21,26;
                  (real_mul:real->real->real)
                  ((real_mul:real->real->real) (c:real)
                  ((real_of_num:num->real)((SUC:num->num) (n:num))))
                  ((real_inv:real->real)
                  ((real_of_num:num->real)((SUC:num->num) (n:num)))) =
                  (real_mul:real->real->real) (c:real)
                  ((real_of_num:num->real)1) [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC]),4,9,12,21,27;
                  (real_mul:real->real->real)
                  ((real_mul:real->real->real) (c:real)
                  ((real_of_num:num->real)((SUC:num->num) (n:num))))
                  ((real_inv:real->real)
                  ((real_of_num:num->real)((SUC:num->num) (n:num)))) =
                  (c:real) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID]),4,9,12,21,28;
                  (real_mul:real->real->real)
                  ((real_inv:real->real)
                  ((real_of_num:num->real)((SUC:num->num) (n:num))))
                  ((real_mul:real->real->real) (c:real)
                  ((real_of_num:num->real)((SUC:num->num) (n:num)))) =
                  (c:real) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM]),4,9,12,21,29;
                  (real_mul:real->real->real) (b:real)
                  ((real_mul:real->real->real)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)((SUC:num->num) (n:num))))
                  ((real_mul:real->real->real) (c:real)
                  ((real_of_num:num->real)((SUC:num->num) (n:num))))) =
                  (real_mul:real->real->real) (b:real) (c:real) [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),4,9,12,21,30;
                  (real_mul:real->real->real) (a':real)
                  ((real_mul:real->real->real) (b:real)
                  ((real_mul:real->real->real)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)((SUC:num->num) (n:num))))
                  ((real_mul:real->real->real) (c:real)
                  ((real_of_num:num->real)((SUC:num->num) (n:num)))))) =
                  (real_mul:real->real->real) (a':real)
                  ((real_mul:real->real->real) (b:real) (c:real)) [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),4,9,12,21,31;
                  (real_mul:real->real->real)
                  ((real_mul:real->real->real) (a':real)
                  ((real_mul:real->real->real) (b:real)
                  ((real_mul:real->real->real)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)((SUC:num->num) (n:num))))
                  (c:real))))
                  ((real_of_num:num->real)((SUC:num->num) (n:num))) =
                  (real_mul:real->real->real) (a':real)
                  ((real_mul:real->real->real) (b:real) (c:real)) [33]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC]),4,9,12,21,32;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM]),4,9,12,21,33;
                !(a:real) (b:real) (c:real).
                    (real_mul:real->real->real)
                    ((real_of_num:num->real)((SUC:num->num) (n:num)))
                    ((real_mul:real->real->real) (a:real)
                    ((real_mul:real->real->real) (b:real)
                    ((real_mul:real->real->real)
                     ((real_inv:real->real)
                     ((real_of_num:num->real)((SUC:num->num) (n:num))))
                    (c:real)))) =
                    (real_mul:real->real->real) (a:real)
                    ((real_mul:real->real->real) (b:real) (c:real)) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT GEN_TAC),4,9,12,21,24;
                (real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((poly:(real)list->real->real)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (x:real))
                 ((poly:(real)list->real->real)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (n:num))
                 (x:real)))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (q:(real)list))
                (x:real)))
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)((SUC:num->num) (n:num)))
                 ((poly:(real)list->real->real)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (n:num))
                 (x:real)))
                ((poly:(real)list->real->real) (q:(real)list) (x:real))) =
                (real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((poly:(real)list->real->real)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (x:real))
                ((poly:(real)list->real->real)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (n:num))
                (x:real)))
                ((poly:(real)list->real->real) (r:(real)list) (x:real))
                ==> (real_mul:real->real->real)
                    ((real_of_num:num->real)((SUC:num->num) (n:num)))
                    ((real_mul:real->real->real)
                     ((poly:(real)list->real->real)
                      ((poly_exp:(real)list->num->(real)list)
                       [(real_neg:real->real) (a:real);
                        (real_of_num:num->real)1]
                      (n:num))
                     (x:real))
                    ((poly:(real)list->real->real) (q:(real)list)
                    (x:real))) =
                    (real_mul:real->real->real)
                    ((poly:(real)list->real->real)
                     ((poly_exp:(real)list->num->(real)list)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     (n:num))
                    (x:real))
                    ((real_mul:real->real->real)
                     ((poly:(real)list->real->real)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     (x:real))
                    ((real_add:real->real->real)
                     ((poly:(real)list->real->real) (r:(real)list)
                     (x:real))
                    ((real_neg:real->real)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (q:(real)list))
                    (x:real))))) [35]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),4,9,12,21;
                (real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((poly:(real)list->real->real)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  ((SUC:num->num) (n:num)))
                 (x:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (q:(real)list))
                (x:real)))
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)((SUC:num->num) (n:num)))
                 ((poly:(real)list->real->real)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (n:num))
                 (x:real)))
                ((poly:(real)list->real->real) (q:(real)list) (x:real))) =
                (real_mul:real->real->real)
                ((poly:(real)list->real->real)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((SUC:num->num) (n:num)))
                (x:real))
                ((poly:(real)list->real->real) (r:(real)list) (x:real))
                ==> (real_mul:real->real->real)
                    ((real_of_num:num->real)((SUC:num->num) (n:num)))
                    ((real_mul:real->real->real)
                     ((poly:(real)list->real->real)
                      ((poly_exp:(real)list->num->(real)list)
                       [(real_neg:real->real) (a:real);
                        (real_of_num:num->real)1]
                      (n:num))
                     (x:real))
                    ((poly:(real)list->real->real) (q:(real)list)
                    (x:real))) =
                    (real_mul:real->real->real)
                    ((poly:(real)list->real->real)
                     ((poly_exp:(real)list->num->(real)list)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     (n:num))
                    (x:real))
                    ((real_mul:real->real->real)
                     ((poly:(real)list->real->real)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     (x:real))
                    ((poly:(real)list->real->real)
                     ((poly_add:(real)list->(real)list->(real)list)
                      (r:(real)list)
                     ((poly_neg:(real)list->(real)list)
                     ((poly_diff:(real)list->(real)list)
                     (q:(real)list))))
                    (x:real))) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [poly_exp; POLY_MUL; POLY_ADD; POLY_NEG]),4,9,12,21,35;
                (real_mul:real->real->real)
                ((real_of_num:num->real)((SUC:num->num) (n:num)))
                ((real_mul:real->real->real)
                 ((poly:(real)list->real->real)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (n:num))
                 (x:real))
                ((poly:(real)list->real->real) (q:(real)list) (x:real))) =
                (real_mul:real->real->real)
                ((poly:(real)list->real->real)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (n:num))
                (x:real))
                ((real_mul:real->real->real)
                 ((poly:(real)list->real->real)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (x:real))
                ((poly:(real)list->real->real)
                 ((poly_add:(real)list->(real)list->(real)list)
                  (r:(real)list)
                 ((poly_neg:(real)list->(real)list)
                 ((poly_diff:(real)list->(real)list) (q:(real)list))))
                (x:real))) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "x:real")))),4,9,12,21,36;
                (real_mul:real->real->real)
                ((real_of_num:num->real)((SUC:num->num) (n:num)))
                ((real_mul:real->real->real)
                 ((poly:(real)list->real->real)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (n:num))
                 (x:real))
                ((poly:(real)list->real->real) (q:(real)list) (x:real))) =
                (real_mul:real->real->real)
                ((real_of_num:num->real)((SUC:num->num) (n:num)))
                ((real_mul:real->real->real)
                 ((poly:(real)list->real->real)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (n:num))
                 (x:real))
                ((real_mul:real->real->real)
                 ((poly:(real)list->real->real)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (x:real))
                ((real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((SUC:num->num) (n:num))))
                ((poly:(real)list->real->real)
                 ((poly_add:(real)list->(real)list->(real)list)
                  (r:(real)list)
                 ((poly_neg:(real)list->(real)list)
                 ((poly_diff:(real)list->(real)list) (q:(real)list))))
                (x:real))))) [38] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!a b c. &(SUC n) * a * b * inv(&(SUC n)) * c =\n                          a * b * c")
  (fun th -> REWRITE_TAC [th])),4,9,12,21,34,37;
                (real_mul:real->real->real)
                ((real_of_num:num->real)((SUC:num->num) (n:num)))
                ((poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (n:num))
                 (q:(real)list))
                (x:real)) =
                (real_mul:real->real->real)
                ((real_of_num:num->real)((SUC:num->num) (n:num)))
                ((poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (n:num))
                 ((poly_mul:(real)list->(real)list->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((poly_cmul:real->(real)list->(real)list)
                  ((real_inv:real->real)
                  ((real_of_num:num->real)((SUC:num->num) (n:num))))
                 ((poly_add:(real)list->(real)list->(real)list)
                  (r:(real)list)
                 ((poly_neg:(real)list->(real)list)
                 ((poly_diff:(real)list->(real)list) (q:(real)list)))))))
                (x:real)) [39]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [POLY_MUL; POLY_CMUL]),4,9,12,21,38;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!a b. (&(SUC n) * a = &(SUC n) * b) ==> (a = b)")
  MATCH_MP_TAC),4,9,12,21,23,39;
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               (n:num))
              (q:(real)list)) =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               (n:num))
              ((poly_mul:(real)list->(real)list->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((poly_cmul:real->(real)list->(real)list)
               ((real_inv:real->real)
               ((real_of_num:num->real)((SUC:num->num) (n:num))))
              ((poly_add:(real)list->(real)list->(real)list)
               (r:(real)list)
              ((poly_neg:(real)list->(real)list)
              ((poly_diff:(real)list->(real)list) (q:(real)list))))))) [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),4,9,12,21,22;
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               (n:num))
              (q:(real)list)) =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               (n:num))
              ((poly_mul:(real)list->(real)list->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((poly_cmul:real->(real)list->(real)list)
               ((real_inv:real->real)
               ((real_of_num:num->real)((SUC:num->num) (n:num))))
              ((poly_add:(real)list->(real)list->(real)list)
               (r:(real)list)
              ((poly_neg:(real)list->(real)list)
              ((poly_diff:(real)list->(real)list) (q:(real)list)))))))
              ==> (poly:(real)list->real->real) (q:(real)list) =
                  (poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  ((poly_cmul:real->(real)list->(real)list)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)((SUC:num->num) (n:num))))
                  ((poly_add:(real)list->(real)list->(real)list)
                   (r:(real)list)
                  ((poly_neg:(real)list->(real)list)
                  ((poly_diff:(real)list->(real)list) (q:(real)list)))))) [41]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [POLY_MUL_LCANCEL; POLY_EXP_PRIME_EQ_0]),4,9,12,21;
              (poly:(real)list->real->real) (q:(real)list) =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((poly_cmul:real->(real)list->(real)list)
               ((real_inv:real->real)
               ((real_of_num:num->real)((SUC:num->num) (n:num))))
              ((poly_add:(real)list->(real)list->(real)list)
               (r:(real)list)
              ((poly_neg:(real)list->(real)list)
              ((poly_diff:(real)list->(real)list) (q:(real)list)))))) [42] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(poly:(real)list->real->real)\n((poly_mul:(real)list->(real)list->(real)list)\n ((poly_exp:(real)list->num->(real)list)\n  [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n (n:num))\n(q:(real)list)) =\n(poly:(real)list->real->real)\n((poly_mul:(real)list->(real)list->(real)list)\n ((poly_exp:(real)list->num->(real)list)\n  [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n (n:num))\n((poly_mul:(real)list->(real)list->(real)list)\n [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n((poly_cmul:real->(real)list->(real)list)\n ((real_inv:real->real) ((real_of_num:num->real)((SUC:num->num) (n:num))))\n((poly_add:(real)list->(real)list->(real)list) (r:(real)list)\n((poly_neg:(real)list->(real)list)\n((poly_diff:(real)list->(real)list) (q:(real)list)))))))")
  MP_TAC),4,9,12,21,40,41;
              ?(q':(real)list).
                  (poly:(real)list->real->real) (q:(real)list) =
                  (poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (q':(real)list)) [43]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(poly_cmul:real->(real)list->(real)list)\n((real_inv:real->real) ((real_of_num:num->real)((SUC:num->num) (n:num))))\n((poly_add:(real)list->(real)list->(real)list) (r:(real)list)\n((poly_neg:(real)list->(real)list)\n((poly_diff:(real)list->(real)list) (q:(real)list))))")),4,9,12,21,42;
              ~(poly_divides:(real)list->(real)list->bool)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
               (q:(real)list)
              ==> (F:bool) [44]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [divides]),4,9,12,21,43;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "~(poly_divides:(real)list->(real)list->bool)\n [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n (q:(real)list)")),4,9,12,11,21,44;
            ~(?(q':(real)list).
                  !(x:real).
                      (real_add:real->real->real)
                      ((real_mul:real->real->real)
                       ((poly:(real)list->real->real)
                        ((poly_exp:(real)list->num->(real)list)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1]
                        ((SUC:num->num) (n:num)))
                       (x:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (q:(real)list))
                      (x:real)))
                      ((real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)((SUC:num->num)
                                                (n:num)))
                       ((poly:(real)list->real->real)
                        ((poly_exp:(real)list->num->(real)list)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1]
                        (n:num))
                       (x:real)))
                      ((poly:(real)list->real->real) (q:(real)list)
                      (x:real))) =
                      (real_mul:real->real->real)
                      ((poly:(real)list->real->real)
                       ((poly_exp:(real)list->num->(real)list)
                        [(real_neg:real->real) (a:real);
                         (real_of_num:num->real)1]
                       ((SUC:num->num) (n:num)))
                      (x:real))
                      ((poly:(real)list->real->real) (q':(real)list)
                      (x:real))) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:real list") ASSUME_TAC)),4,9,12,11,20;
            ~(poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((SUC:num->num) (n:num)))
             ((poly_diff:(real)list->(real)list)
             ((poly_mul:(real)list->(real)list->(real)list)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((SUC:num->num) (n:num)))
             (q:(real)list))) [46] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [FUN_EQ_THM;
  divides;
  POLY_DIFF_MUL;
  POLY_DIFF_EXP_PRIME;
  POLY_ADD;
  POLY_MUL;
  POLY_CMUL]),4,9,12,11,45;
            (poly_divides:(real)list->(real)list->bool)
            ((poly_exp:(real)list->num->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (n:num))
            ((poly_diff:(real)list->(real)list)
            ((poly_mul:(real)list->(real)list->(real)list)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((SUC:num->num) (n:num)))
            (q:(real)list))) /\
            ~(poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((SUC:num->num) (n:num)))
             ((poly_diff:(real)list->(real)list)
             ((poly_mul:(real)list->(real)list->(real)list)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((SUC:num->num) (n:num)))
             (q:(real)list))) [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,9,12,11,19,46;
            (poly_divides:(real)list->(real)list->bool)
            ((poly_exp:(real)list->num->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (n:num))
            ((poly_diff:(real)list->(real)list) (p:(real)list)) /\
            ~(poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((SUC:num->num) (n:num)))
             ((poly_diff:(real)list->(real)list) (p:(real)list)) [48] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!(r:(real)list).\n    (poly_divides:(real)list->(real)list->bool) (r:(real)list)\n    ((poly_diff:(real)list->(real)list) (p:(real)list)) =\n    (poly_divides:(real)list->(real)list->bool) (r:(real)list)\n    ((poly_diff:(real)list->(real)list)\n    ((poly_mul:(real)list->(real)list->(real)list)\n     ((poly_exp:(real)list->num->(real)list)\n      [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n     ((SUC:num->num) (n:num)))\n    (q:(real)list)))")
  (fun th -> REWRITE_TAC [th])),4,9,12,11,13,47;
            ~((poly:(real)list->real->real)
              ((poly_diff:(real)list->(real)list) (p:(real)list)) =
              (poly:(real)list->real->real) []) /\
            (poly_divides:(real)list->(real)list->bool)
            ((poly_exp:(real)list->num->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (n:num))
            ((poly_diff:(real)list->(real)list) (p:(real)list)) /\
            ~(poly_divides:(real)list->(real)list->bool)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             ((SUC:num->num) (n:num)))
             ((poly_diff:(real)list->(real)list) (p:(real)list)) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,9,12,11,48;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC ORDER_UNIQUE),4,9,12,11,49;
          (poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list)
           ((poly_exp:(real)list->num->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           ((SUC:num->num) (n:num)))
          (q:(real)list)) /\
          ~(poly_divides:(real)list->(real)list->bool)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           (q:(real)list)
          ==> (n:num) =
              (order:real->(real)list->num) (a:real)
              ((poly_diff:(real)list->(real)list) (p:(real)list)) [50]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,9,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_SUC; SUC_INJ]),4,9,50;
        !(n:num).
            (poly:(real)list->real->real) (p:(real)list) =
            (poly:(real)list->real->real)
            ((poly_mul:(real)list->(real)list->(real)list)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (n:num))
            (q:(real)list)) /\
            ~(poly_divides:(real)list->(real)list->bool)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (q:(real)list)
            ==> ~((n:num) = 0)
            ==> (n:num) =
                (SUC:num->num)
                ((order:real->(real)list->num) (a:real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))) [51]
          by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,7,8;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "order a p"), (parse_term "n:num"))),4,51;
      ~((poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real) [])
      ==> ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0)
      ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
          (SUC:num->num)
          ((order:real->(real)list->num) (a:real)
          ((poly_diff:(real)list->(real)list) (p:(real)list))) [52] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o)
     ((o) (X_CHOOSE_THEN (parse_term "q:real list") MP_TAC)
        (SPEC (parse_term "a:real"))) (MATCH_MP ORDER_DECOMP))),4,6;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "~(poly p = poly [])") MP_TAC),4,5,52;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now justify the standard squarefree decomposition, i.e. f / gcd(f,f').    *)
(* ------------------------------------------------------------------------- *)

let POLY_SQUAREFREE_DECOMP_ORDER = Miz3_inline.prove
 (`!p q d e r s.
        ~(poly (diff p) = poly []) /\
        (poly p = poly (q ** d)) /\
        (poly (diff p) = poly (e ** d)) /\
        (poly d = poly (r ** p ++ s ** diff p))
        ==> !a. order a q = (if order a p = 0 then 0 else 1)`,
  ("@binding:Library/poly.ml:1014:4:POLY_SQUAREFREE_DECOMP_ORDER:0", {miz|!(p:(real)list) (q:(real)list) (d:(real)list) 
    (e:(real)list) (r:(real)list) (s:(real)list).
    ~((poly:(real)list->real->real)
      ((poly_diff:(real)list->(real)list) (p:(real)list)) =
      (poly:(real)list->real->real) []) /\
    (poly:(real)list->real->real) (p:(real)list) =
    (poly:(real)list->real->real)
    ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
    (d:(real)list)) /\
    (poly:(real)list->real->real)
    ((poly_diff:(real)list->(real)list) (p:(real)list)) =
    (poly:(real)list->real->real)
    ((poly_mul:(real)list->(real)list->(real)list) (e:(real)list)
    (d:(real)list)) /\
    (poly:(real)list->real->real) (d:(real)list) =
    (poly:(real)list->real->real)
    ((poly_add:(real)list->(real)list->(real)list)
     ((poly_mul:(real)list->(real)list->(real)list) (r:(real)list)
     (p:(real)list))
    ((poly_mul:(real)list->(real)list->(real)list) (s:(real)list)
    ((poly_diff:(real)list->(real)list) (p:(real)list))))
    ==> (!(a:real).
             (order:real->(real)list->num) (a:real) (q:(real)list) =
             (if (order:real->(real)list->num) (a:real) (p:(real)list) =
                 0
              then 0
              else 1)) [1]
proof
  !(r:(real)list) (s:(real)list) (e:(real)list) 
      (d:(real)list) (q:(real)list) (p:(real)list) 
      (a:real).
      (poly:(real)list->real->real) (d:(real)list) =
      (poly:(real)list->real->real)
      ((poly_add:(real)list->(real)list->(real)list)
       ((poly_mul:(real)list->(real)list->(real)list) (r:(real)list)
       (p:(real)list))
      ((poly_mul:(real)list->(real)list->(real)list) (s:(real)list)
      ((poly_diff:(real)list->(real)list) (p:(real)list))))
      ==> (poly:(real)list->real->real)
          ((poly_diff:(real)list->(real)list) (p:(real)list)) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list) (e:(real)list)
          (d:(real)list))
      ==> (poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
          (d:(real)list))
      ==> ~((poly:(real)list->real->real)
            ((poly_diff:(real)list->(real)list) (p:(real)list)) =
            (poly:(real)list->real->real) [])
      ==> (order:real->(real)list->num) (a:real) (q:(real)list) =
          (if (order:real->(real)list->num) (a:real) (p:(real)list) = 0
           then 0
           else 1) [2]
  proof
    let r s e d q p be (real)list;
    let a be real;
    assume (poly:(real)list->real->real) (d:(real)list) =
           (poly:(real)list->real->real)
           ((poly_add:(real)list->(real)list->(real)list)
            ((poly_mul:(real)list->(real)list->(real)list)
             (r:(real)list)
            (p:(real)list))
           ((poly_mul:(real)list->(real)list->(real)list)
            (s:(real)list)
           ((poly_diff:(real)list->(real)list) (p:(real)list)))) [3];
    assume (poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list)) =
           (poly:(real)list->real->real)
           ((poly_mul:(real)list->(real)list->(real)list)
            (e:(real)list)
           (d:(real)list)) [4];
    assume (poly:(real)list->real->real) (p:(real)list) =
           (poly:(real)list->real->real)
           ((poly_mul:(real)list->(real)list->(real)list)
            (q:(real)list)
           (d:(real)list)) [5];
    assume ~((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list)) =
             (poly:(real)list->real->real) []) [6];
    (order:real->(real)list->num) (a:real) (p:(real)list) =
    (order:real->(real)list->num) (a:real)
    ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
    (d:(real)list)) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC ORDER_POLY),6,5,4,3,5;
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) []) [8]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [POLY_DIFF_ZERO]),6,5,4,3;
    ~((poly:(real)list->real->real)
      ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
      (d:(real)list)) =
      (poly:(real)list->real->real) []) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV) [SYM th])),6,5,4,3,8;
    (order:real->(real)list->num) (a:real)
    ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
    (d:(real)list)) =
    (order:real->(real)list->num) (a:real) (q:(real)list) +
    (order:real->(real)list->num) (a:real) (d:(real)list) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC ORDER_MUL),6,5,4,3,9;
    (order:real->(real)list->num) (a:real) (p:(real)list) =
    (order:real->(real)list->num) (a:real)
    ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
    (d:(real)list)) /\
    (order:real->(real)list->num) (a:real)
    ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
    (d:(real)list)) =
    (order:real->(real)list->num) (a:real) (q:(real)list) +
    (order:real->(real)list->num) (a:real) (d:(real)list) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,7,10;
    ?(y:num).
        (order:real->(real)list->num) (a:real) (p:(real)list) = (y:num) /\
        (y:num) =
        (order:real->(real)list->num) (a:real) (q:(real)list) +
        (order:real->(real)list->num) (a:real) (d:(real)list) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "order a (q ** d)")),6,5,4,3,11;
    (order:real->(real)list->num) (a:real) (p:(real)list) =
    (order:real->(real)list->num) (a:real) (q:(real)list) +
    (order:real->(real)list->num) (a:real) (d:(real)list) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),6,5,4,3,12;
    (order:real->(real)list->num) (a:real) (p:(real)list) = 0
    ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
        (order:real->(real)list->num) (a:real) (q:(real)list) +
        (order:real->(real)list->num) (a:real) (d:(real)list)
    ==> (order:real->(real)list->num) (a:real) (q:(real)list) =
        (if (order:real->(real)list->num) (a:real) (p:(real)list) = 0
         then 0
         else 1) [14]
    proof
      assume (order:real->(real)list->num) (a:real) (p:(real)list) = 0 [15];
      0 =
      (order:real->(real)list->num) (a:real) (q:(real)list) +
      (order:real->(real)list->num) (a:real) (d:(real)list)
      ==> (order:real->(real)list->num) (a:real) (q:(real)list) = 0 [16]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),6,5,4,3,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,15,16;
    ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0)
    ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
        (order:real->(real)list->num) (a:real) (q:(real)list) +
        (order:real->(real)list->num) (a:real) (d:(real)list)
    ==> (order:real->(real)list->num) (a:real) (q:(real)list) =
        (if (order:real->(real)list->num) (a:real) (p:(real)list) = 0
         then 0
         else 1) [17]
    proof
      assume ~((order:real->(real)list->num) (a:real) (p:(real)list) =
               0) [18];
      (order:real->(real)list->num) (a:real)
      ((poly_diff:(real)list->(real)list) (p:(real)list)) =
      (order:real->(real)list->num) (a:real)
      ((poly_mul:(real)list->(real)list->(real)list) (e:(real)list)
      (d:(real)list)) [19]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [ORDER_POLY]),6,5,4,3,18;
      (order:real->(real)list->num) (a:real)
      ((poly_mul:(real)list->(real)list->(real)list) (e:(real)list)
      (d:(real)list)) =
      (order:real->(real)list->num) (a:real) (e:(real)list) +
      (order:real->(real)list->num) (a:real) (d:(real)list) [20]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [ORDER_MUL]),6,5,4,3,18;
      (order:real->(real)list->num) (a:real)
      ((poly_diff:(real)list->(real)list) (p:(real)list)) =
      (order:real->(real)list->num) (a:real)
      ((poly_mul:(real)list->(real)list->(real)list) (e:(real)list)
      (d:(real)list)) /\
      (order:real->(real)list->num) (a:real)
      ((poly_mul:(real)list->(real)list->(real)list) (e:(real)list)
      (d:(real)list)) =
      (order:real->(real)list->num) (a:real) (e:(real)list) +
      (order:real->(real)list->num) (a:real) (d:(real)list) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,18,19,20;
      ?(y:num).
          (order:real->(real)list->num) (a:real)
          ((poly_diff:(real)list->(real)list) (p:(real)list)) =
          (y:num) /\
          (y:num) =
          (order:real->(real)list->num) (a:real) (e:(real)list) +
          (order:real->(real)list->num) (a:real) (d:(real)list) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "order a (e ** d)")),6,5,4,3,18,21;
      (order:real->(real)list->num) (a:real)
      ((poly_diff:(real)list->(real)list) (p:(real)list)) =
      (order:real->(real)list->num) (a:real) (e:(real)list) +
      (order:real->(real)list->num) (a:real) (d:(real)list) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),6,5,4,3,18,22;
      ~((poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real) [])
      ==> (order:real->(real)list->num) (a:real)
          ((poly_diff:(real)list->(real)list) (p:(real)list)) =
          (order:real->(real)list->num) (a:real) (e:(real)list) +
          (order:real->(real)list->num) (a:real) (d:(real)list)
      ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
          (order:real->(real)list->num) (a:real) (q:(real)list) +
          (order:real->(real)list->num) (a:real) (d:(real)list)
      ==> (order:real->(real)list->num) (a:real) (q:(real)list) = 1 [24]
      proof
        assume ~((poly:(real)list->real->real) (p:(real)list) =
                 (poly:(real)list->real->real) []) [25];
        (order:real->(real)list->num) (a:real)
        ((poly_diff:(real)list->(real)list) (p:(real)list)) =
        (PRE:num->num)
        ((order:real->(real)list->num) (a:real) (p:(real)list))
        ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
            (SUC:num->num)
            ((order:real->(real)list->num) (a:real)
            ((poly_diff:(real)list->(real)list) (p:(real)list)))
        ==> (order:real->(real)list->num) (a:real)
            ((poly_diff:(real)list->(real)list) (p:(real)list)) =
            (order:real->(real)list->num) (a:real) (e:(real)list) +
            (order:real->(real)list->num) (a:real) (d:(real)list)
        ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
            (order:real->(real)list->num) (a:real) (q:(real)list) +
            (order:real->(real)list->num) (a:real) (d:(real)list)
        ==> (order:real->(real)list->num) (a:real) (q:(real)list) = 1 [26]
        proof
          assume (order:real->(real)list->num) (a:real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list)) =
                 (PRE:num->num)
                 ((order:real->(real)list->num) (a:real)
                 (p:(real)list)) [27];
          (PRE:num->num)
          ((order:real->(real)list->num) (a:real) (p:(real)list)) <=
          (order:real->(real)list->num) (a:real) (p:(real)list) [28]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),6,5,4,3,18,25,27;
          (order:real->(real)list->num) (a:real)
          ((poly_diff:(real)list->(real)list) (p:(real)list)) <=
          (order:real->(real)list->num) (a:real) (p:(real)list) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ASSUME
     (parse_term
        "(order:real->(real)list->num) (a:real)\n((poly_diff:(real)list->(real)list) (p:(real)list)) =\n(PRE:num->num) ((order:real->(real)list->num) (a:real) (p:(real)list))")]),6,5,4,3,18,25,27,28;
          (poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real) [] \/
          (order:real->(real)list->num) (a:real)
          ((poly_diff:(real)list->(real)list) (p:(real)list)) <=
          (order:real->(real)list->num) (a:real) (p:(real)list) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),6,5,4,3,18,25,27,29;
          (poly_divides:(real)list->(real)list->bool)
          ((poly_exp:(real)list->num->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          ((order:real->(real)list->num) (a:real)
          ((poly_diff:(real)list->(real)list) (p:(real)list))))
          (p:(real)list) /\
          (poly_divides:(real)list->(real)list->bool)
          ((poly_exp:(real)list->num->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          ((order:real->(real)list->num) (a:real)
          ((poly_diff:(real)list->(real)list) (p:(real)list))))
          ((poly_diff:(real)list->(real)list) (p:(real)list)) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ORDER_DIVIDES; LE_REFL]),6,5,4,3,18,25,27,30;
          !(f:(real)list).
              (poly:(real)list->real->real)
              ((poly_diff:(real)list->(real)list) (p:(real)list)) =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((order:real->(real)list->num) (a:real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))))
              (f:(real)list))
              ==> (?(q:(real)list).
                       (poly:(real)list->real->real) (p:(real)list) =
                       (poly:(real)list->real->real)
                       ((poly_mul:(real)list->(real)list->(real)list)
                        ((poly_exp:(real)list->num->(real)list)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1]
                        ((order:real->(real)list->num) (a:real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))))
                       (q:(real)list)))
              ==> (?(q:(real)list).
                       (poly:(real)list->real->real)
                       ((poly_add:(real)list->(real)list->(real)list)
                        ((poly_mul:(real)list->(real)list->(real)list)
                         (r:(real)list)
                        (p:(real)list))
                       ((poly_mul:(real)list->(real)list->(real)list)
                        (s:(real)list)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list)))) =
                       (poly:(real)list->real->real)
                       ((poly_mul:(real)list->(real)list->(real)list)
                        ((poly_exp:(real)list->num->(real)list)
                         [(real_neg:real->real) (a:real);
                          (real_of_num:num->real)1]
                        ((order:real->(real)list->num) (a:real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))))
                       (q:(real)list))) [32]
          proof
            let f be (real)list;
            assume (poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list)) =
                   (poly:(real)list->real->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                   ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
                   ((order:real->(real)list->num) (a:real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))))
                   (f:(real)list)) [33];
            !(g:(real)list).
                (poly:(real)list->real->real) (p:(real)list) =
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 ((poly_exp:(real)list->num->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 ((order:real->(real)list->num) (a:real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))))
                (g:(real)list))
                ==> (?(q:(real)list).
                         (poly:(real)list->real->real)
                         ((poly_add:(real)list->(real)list->(real)list)
                          ((poly_mul:(real)list->(real)list->(real)list)
                           (r:(real)list)
                          (p:(real)list))
                         ((poly_mul:(real)list->(real)list->(real)list)
                          (s:(real)list)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list)))) =
                         (poly:(real)list->real->real)
                         ((poly_mul:(real)list->(real)list->(real)list)
                          ((poly_exp:(real)list->num->(real)list)
                           [(real_neg:real->real) (a:real);
                            (real_of_num:num->real)1]
                          ((order:real->(real)list->num) (a:real)
                          ((poly_diff:(real)list->(real)list)
                          (p:(real)list))))
                         (q:(real)list))) [34]
            proof
              let g be (real)list;
              assume (poly:(real)list->real->real) (p:(real)list) =
                     (poly:(real)list->real->real)
                     ((poly_mul:(real)list->(real)list->(real)list)
                      ((poly_exp:(real)list->num->(real)list)
                       [(real_neg:real->real) (a:real);
                        (real_of_num:num->real)1]
                      ((order:real->(real)list->num) (a:real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))))
                     (g:(real)list)) [35];
              !(x:real).
                  (real_add:real->real->real)
                  ((real_mul:real->real->real)
                   ((poly:(real)list->real->real) (r:(real)list)
                   (x:real))
                  ((real_mul:real->real->real)
                   ((poly:(real)list->real->real)
                    ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    ((order:real->(real)list->num) (a:real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))))
                   (x:real))
                  ((poly:(real)list->real->real) (g:(real)list)
                  (x:real))))
                  ((real_mul:real->real->real)
                   ((poly:(real)list->real->real) (s:(real)list)
                   (x:real))
                  ((real_mul:real->real->real)
                   ((poly:(real)list->real->real)
                    ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    ((order:real->(real)list->num) (a:real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))))
                   (x:real))
                  ((poly:(real)list->real->real) (f:(real)list)
                  (x:real)))) =
                  (real_mul:real->real->real)
                  ((poly:(real)list->real->real)
                   ((poly_exp:(real)list->num->(real)list)
                    [(real_neg:real->real) (a:real);
                     (real_of_num:num->real)1]
                   ((order:real->(real)list->num) (a:real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))))
                  (x:real))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((poly:(real)list->real->real) (r:(real)list)
                    (x:real))
                   ((poly:(real)list->real->real) (g:(real)list)
                   (x:real)))
                  ((real_mul:real->real->real)
                   ((poly:(real)list->real->real) (s:(real)list)
                   (x:real))
                  ((poly:(real)list->real->real) (f:(real)list)
                  (x:real)))) [36]
                by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),33,35;
              (poly:(real)list->real->real)
              ((poly_add:(real)list->(real)list->(real)list)
               ((poly_mul:(real)list->(real)list->(real)list)
                (r:(real)list)
               (p:(real)list))
              ((poly_mul:(real)list->(real)list->(real)list)
               (s:(real)list)
              ((poly_diff:(real)list->(real)list) (p:(real)list)))) =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               ((order:real->(real)list->num) (a:real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))))
              ((poly_add:(real)list->(real)list->(real)list)
               ((poly_mul:(real)list->(real)list->(real)list)
                (r:(real)list)
               (g:(real)list))
              ((poly_mul:(real)list->(real)list->(real)list)
               (s:(real)list)
              (f:(real)list)))) [37]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [FUN_EQ_THM; POLY_MUL; POLY_ADD]),33,35,36;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "r ** g ++ s ** f")),33,35,37;
          qed
            by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "g:real list") ASSUME_TAC)),33,34;
          (?(q:(real)list).
               (poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list)) =
               (poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                ((poly_exp:(real)list->num->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                ((order:real->(real)list->num) (a:real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))))
               (q:(real)list)))
          ==> (?(q:(real)list).
                   (poly:(real)list->real->real) (p:(real)list) =
                   (poly:(real)list->real->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    ((order:real->(real)list->num) (a:real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))))
                   (q:(real)list)))
          ==> (?(q:(real)list).
                   (poly:(real)list->real->real)
                   ((poly_add:(real)list->(real)list->(real)list)
                    ((poly_mul:(real)list->(real)list->(real)list)
                     (r:(real)list)
                    (p:(real)list))
                   ((poly_mul:(real)list->(real)list->(real)list)
                    (s:(real)list)
                   ((poly_diff:(real)list->(real)list) (p:(real)list)))) =
                   (poly:(real)list->real->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    ((order:real->(real)list->num) (a:real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))))
                   (q:(real)list))) [38]
            by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "f:real list") ASSUME_TAC)),32;
          (?(q:(real)list).
               (poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list)) =
               (poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                ((poly_exp:(real)list->num->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                ((order:real->(real)list->num) (a:real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))))
               (q:(real)list)))
          ==> (?(q:(real)list).
                   (poly:(real)list->real->real) (p:(real)list) =
                   (poly:(real)list->real->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    ((order:real->(real)list->num) (a:real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))))
                   (q:(real)list)))
          ==> (?(q:(real)list).
                   (poly:(real)list->real->real) (d:(real)list) =
                   (poly:(real)list->real->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    ((order:real->(real)list->num) (a:real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))))
                   (q:(real)list))) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ASSUME
     (parse_term
        "(poly:(real)list->real->real) (d:(real)list) =\n(poly:(real)list->real->real)\n((poly_add:(real)list->(real)list->(real)list)\n ((poly_mul:(real)list->(real)list->(real)list) (r:(real)list)\n (p:(real)list))\n((poly_mul:(real)list->(real)list->(real)list) (s:(real)list)\n((poly_diff:(real)list->(real)list) (p:(real)list))))")]),6,5,4,3,18,25,27,38;
          (poly_divides:(real)list->(real)list->bool)
          ((poly_exp:(real)list->num->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          ((order:real->(real)list->num) (a:real)
          ((poly_diff:(real)list->(real)list) (p:(real)list))))
          ((poly_diff:(real)list->(real)list) (p:(real)list))
          ==> (poly_divides:(real)list->(real)list->bool)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((order:real->(real)list->num) (a:real)
              ((poly_diff:(real)list->(real)list) (p:(real)list))))
              (p:(real)list)
          ==> (poly_divides:(real)list->(real)list->bool)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((order:real->(real)list->num) (a:real)
              ((poly_diff:(real)list->(real)list) (p:(real)list))))
              (d:(real)list) [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),6,5,4,3,18,25,27,39;
          (poly_divides:(real)list->(real)list->bool)
          ((poly_exp:(real)list->num->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          ((order:real->(real)list->num) (a:real)
          ((poly_diff:(real)list->(real)list) (p:(real)list))))
          (p:(real)list) /\
          (poly_divides:(real)list->(real)list->bool)
          ((poly_exp:(real)list->num->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          ((order:real->(real)list->num) (a:real)
          ((poly_diff:(real)list->(real)list) (p:(real)list))))
          ((poly_diff:(real)list->(real)list) (p:(real)list))
          ==> (poly_divides:(real)list->(real)list->bool)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((order:real->(real)list->num) (a:real)
              ((poly_diff:(real)list->(real)list) (p:(real)list))))
              (d:(real)list) [41]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN MP_TAC)),6,5,4,3,18,25,27,40;
          (poly_divides:(real)list->(real)list->bool)
          ((poly_exp:(real)list->num->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          ((order:real->(real)list->num) (a:real)
          ((poly_diff:(real)list->(real)list) (p:(real)list))))
          (d:(real)list) [42] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(poly_divides:(real)list->(real)list->bool)\n((poly_exp:(real)list->num->(real)list)\n [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n((order:real->(real)list->num) (a:real)\n((poly_diff:(real)list->(real)list) (p:(real)list))))\n(p:(real)list) /\\\n(poly_divides:(real)list->(real)list->bool)\n((poly_exp:(real)list->num->(real)list)\n [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n((order:real->(real)list->num) (a:real)\n((poly_diff:(real)list->(real)list) (p:(real)list))))\n((poly_diff:(real)list->(real)list) (p:(real)list))")
  MP_TAC),6,5,4,3,18,25,27,31,41;
          (poly_divides:(real)list->(real)list->bool)
          ((poly_exp:(real)list->num->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          ((order:real->(real)list->num) (a:real)
          ((poly_diff:(real)list->(real)list) (p:(real)list))))
          (d:(real)list)
          ==> (order:real->(real)list->num) (a:real)
              ((poly_diff:(real)list->(real)list) (p:(real)list)) <=
              (order:real->(real)list->num) (a:real) (d:(real)list) [43]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [POLY_ENTIRE; ORDER_DIVIDES]),6,5,4,3,18,25,27;
          (order:real->(real)list->num) (a:real)
          ((poly_diff:(real)list->(real)list) (p:(real)list)) <=
          (order:real->(real)list->num) (a:real) (d:(real)list) [44] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(poly_divides:(real)list->(real)list->bool)\n((poly_exp:(real)list->num->(real)list)\n [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n((order:real->(real)list->num) (a:real)\n((poly_diff:(real)list->(real)list) (p:(real)list))))\n(d:(real)list)")
  MP_TAC),6,5,4,3,18,25,27,42,43;
          (order:real->(real)list->num) (a:real)
          ((poly_diff:(real)list->(real)list) (p:(real)list)) <=
          (order:real->(real)list->num) (a:real) (d:(real)list)
          ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
              (SUC:num->num)
              ((order:real->(real)list->num) (a:real)
              ((poly_diff:(real)list->(real)list) (p:(real)list)))
          ==> (order:real->(real)list->num) (a:real)
              ((poly_diff:(real)list->(real)list) (p:(real)list)) =
              (order:real->(real)list->num) (a:real) (e:(real)list) +
              (order:real->(real)list->num) (a:real) (d:(real)list)
          ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
              (order:real->(real)list->num) (a:real) (q:(real)list) +
              (order:real->(real)list->num) (a:real) (d:(real)list)
          ==> (order:real->(real)list->num) (a:real) (q:(real)list) = 1 [45]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),6,5,4,3,18,25,27;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(order:real->(real)list->num) (a:real)\n((poly_diff:(real)list->(real)list) (p:(real)list)) <=\n(order:real->(real)list->num) (a:real) (d:(real)list)")
  MP_TAC),6,5,4,3,18,25,27,44,45;
        (PRE:num->num)
        ((order:real->(real)list->num) (a:real) (p:(real)list)) =
        (order:real->(real)list->num) (a:real)
        ((poly_diff:(real)list->(real)list) (p:(real)list))
        ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
            (SUC:num->num)
            ((order:real->(real)list->num) (a:real)
            ((poly_diff:(real)list->(real)list) (p:(real)list)))
        ==> (order:real->(real)list->num) (a:real)
            ((poly_diff:(real)list->(real)list) (p:(real)list)) =
            (order:real->(real)list->num) (a:real) (e:(real)list) +
            (order:real->(real)list->num) (a:real) (d:(real)list)
        ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
            (order:real->(real)list->num) (a:real) (q:(real)list) +
            (order:real->(real)list->num) (a:real) (d:(real)list)
        ==> (order:real->(real)list->num) (a:real) (q:(real)list) = 1 [46]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC SYM)),6,5,4,3,18,25,26;
        (PRE:num->num)
        ((order:real->(real)list->num) (a:real) (p:(real)list)) =
        (PRE:num->num)
        ((SUC:num->num)
        ((order:real->(real)list->num) (a:real)
        ((poly_diff:(real)list->(real)list) (p:(real)list))))
        ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
            (SUC:num->num)
            ((order:real->(real)list->num) (a:real)
            ((poly_diff:(real)list->(real)list) (p:(real)list)))
        ==> (order:real->(real)list->num) (a:real)
            ((poly_diff:(real)list->(real)list) (p:(real)list)) =
            (order:real->(real)list->num) (a:real) (e:(real)list) +
            (order:real->(real)list->num) (a:real) (d:(real)list)
        ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
            (order:real->(real)list->num) (a:real) (q:(real)list) +
            (order:real->(real)list->num) (a:real) (d:(real)list)
        ==> (order:real->(real)list->num) (a:real) (q:(real)list) = 1 [47]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRE]),6,5,4,3,18,25,46;
        (order:real->(real)list->num) (a:real) (p:(real)list) =
        (SUC:num->num)
        ((order:real->(real)list->num) (a:real)
        ((poly_diff:(real)list->(real)list) (p:(real)list)))
        ==> (order:real->(real)list->num) (a:real)
            ((poly_diff:(real)list->(real)list) (p:(real)list)) =
            (order:real->(real)list->num) (a:real) (e:(real)list) +
            (order:real->(real)list->num) (a:real) (d:(real)list)
        ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
            (order:real->(real)list->num) (a:real) (q:(real)list) +
            (order:real->(real)list->num) (a:real) (d:(real)list)
        ==> (order:real->(real)list->num) (a:real) (q:(real)list) = 1 [48]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th -> then_ (MP_TAC th) (MP_TAC (AP_TERM (parse_term "PRE") th)))),6,5,4,3,18,25,47;
        (~((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list)) =
           (poly:(real)list->real->real) []) /\
         ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0)
         ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
             (SUC:num->num)
             ((order:real->(real)list->num) (a:real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))))
        ==> (order:real->(real)list->num) (a:real)
            ((poly_diff:(real)list->(real)list) (p:(real)list)) =
            (order:real->(real)list->num) (a:real) (e:(real)list) +
            (order:real->(real)list->num) (a:real) (d:(real)list)
        ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
            (order:real->(real)list->num) (a:real) (q:(real)list) +
            (order:real->(real)list->num) (a:real) (d:(real)list)
        ==> (order:real->(real)list->num) (a:real) (q:(real)list) = 1 [49]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,18,25,48;
        (order:real->(real)list->num) (a:real)
        ((poly_diff:(real)list->(real)list) (p:(real)list)) =
        (order:real->(real)list->num) (a:real) (e:(real)list) +
        (order:real->(real)list->num) (a:real) (d:(real)list)
        ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
            (order:real->(real)list->num) (a:real) (q:(real)list) +
            (order:real->(real)list->num) (a:real) (d:(real)list)
        ==> (order:real->(real)list->num) (a:real) (q:(real)list) = 1 [50]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "p:real list"; parse_term "a:real"] ORDER_DIFF)),6,5,4,3,18,25,49;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,3,18,25,50;
      (order:real->(real)list->num) (a:real)
      ((poly_diff:(real)list->(real)list) (p:(real)list)) =
      (order:real->(real)list->num) (a:real) (e:(real)list) +
      (order:real->(real)list->num) (a:real) (d:(real)list)
      ==> (order:real->(real)list->num) (a:real) (p:(real)list) =
          (order:real->(real)list->num) (a:real) (q:(real)list) +
          (order:real->(real)list->num) (a:real) (d:(real)list)
      ==> (order:real->(real)list->num) (a:real) (q:(real)list) = 1 [51]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(poly p = poly [])") ASSUME_TAC),6,5,4,3,18,8,24;
      (order:real->(real)list->num) (a:real) (p:(real)list) =
      (order:real->(real)list->num) (a:real) (q:(real)list) +
      (order:real->(real)list->num) (a:real) (d:(real)list)
      ==> (order:real->(real)list->num) (a:real) (q:(real)list) = 1 [52] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(order:real->(real)list->num) (a:real)\n((poly_diff:(real)list->(real)list) (p:(real)list)) =\n(order:real->(real)list->num) (a:real) (e:(real)list) +\n(order:real->(real)list->num) (a:real) (d:(real)list)")
  MP_TAC),6,5,4,3,18,23,51;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,18,52;
    (order:real->(real)list->num) (a:real) (p:(real)list) =
    (order:real->(real)list->num) (a:real) (q:(real)list) +
    (order:real->(real)list->num) (a:real) (d:(real)list)
    ==> (order:real->(real)list->num) (a:real) (q:(real)list) =
        (if (order:real->(real)list->num) (a:real) (p:(real)list) = 0
         then 0
         else 1) [53]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "order a p = 0")),6,5,4,3,14,17;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "order a p = order a q + order a d") MP_TAC),6,5,4,3,13,53;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Define being "squarefree" --- NB with respect to real roots only.         *)
(* ------------------------------------------------------------------------- *)

let rsquarefree = new_definition
  `rsquarefree p <=> ~(poly p = poly []) /\
                     !a. (order a p = 0) \/ (order a p = 1)`;;

(* ------------------------------------------------------------------------- *)
(* Standard squarefree criterion and rephasing of squarefree decomposition.  *)
(* ------------------------------------------------------------------------- *)

let RSQUAREFREE_ROOTS = Miz3_inline.prove
 (`!p. rsquarefree p <=> !a. ~((poly p a = &0) /\ (poly (diff p) a = &0))`,
  ("@binding:Library/poly.ml:1074:4:RSQUAREFREE_ROOTS:0", {miz|!(p:(real)list).
    (rsquarefree:(real)list->bool) (p:(real)list) =
    (!(a:real).
         ~((poly:(real)list->real->real) (p:(real)list) (a:real) =
           (real_of_num:num->real)0 /\
           (poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
           (a:real) =
           (real_of_num:num->real)0)) [1]
proof
  let p be (real)list;
  (poly:(real)list->real->real) (p:(real)list) =
  (poly:(real)list->real->real) []
  ==> (~((poly:(real)list->real->real) (p:(real)list) =
         (poly:(real)list->real->real) []) /\
       (!(a:real).
            (order:real->(real)list->num) (a:real) (p:(real)list) = 0 \/
            (order:real->(real)list->num) (a:real) (p:(real)list) = 1)) =
      (!(a:real).
           ~((poly:(real)list->real->real) (p:(real)list) (a:real) =
             (real_of_num:num->real)0 /\
             (poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
             (a:real) =
             (real_of_num:num->real)0)) [2]
  proof
    assume (poly:(real)list->real->real) (p:(real)list) =
           (poly:(real)list->real->real) [] [3];
    ~(!(a:real).
          ~((poly:(real)list->real->real) [] (a:real) =
            (real_of_num:num->real)0 /\
            (poly:(real)list->real->real) [] (a:real) =
            (real_of_num:num->real)0)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [poly; NOT_FORALL_THM]),3;
    ~(!(a:real).
          ~((poly:(real)list->real->real) [] (a:real) =
            (real_of_num:num->real)0 /\
            (poly:(real)list->real->real)
            ((poly_diff:(real)list->(real)list) (p:(real)list))
            (a:real) =
            (real_of_num:num->real)0)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (MATCH_MP POLY_DIFF_ZERO))),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,5;
  ~((poly:(real)list->real->real) (p:(real)list) =
    (poly:(real)list->real->real) [])
  ==> (~((poly:(real)list->real->real) (p:(real)list) =
         (poly:(real)list->real->real) []) /\
       (!(a:real).
            (order:real->(real)list->num) (a:real) (p:(real)list) = 0 \/
            (order:real->(real)list->num) (a:real) (p:(real)list) = 1)) =
      (!(a:real).
           ~((poly:(real)list->real->real) (p:(real)list) (a:real) =
             (real_of_num:num->real)0 /\
             (poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
             (a:real) =
             (real_of_num:num->real)0)) [6]
  proof
    assume ~((poly:(real)list->real->real) (p:(real)list) =
             (poly:(real)list->real->real) []) [7];
    (poly:(real)list->real->real)
    ((poly_diff:(real)list->(real)list) (p:(real)list)) =
    (poly:(real)list->real->real) []
    ==> (!(a:real).
             (order:real->(real)list->num) (a:real) (p:(real)list) = 0 \/
             (order:real->(real)list->num) (a:real) (p:(real)list) = 1) =
        (!(a:real).
             ~((poly:(real)list->real->real) (p:(real)list) (a:real) =
               (real_of_num:num->real)0 /\
               (poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
               (a:real) =
               (real_of_num:num->real)0)) [8]
    proof
      assume (poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list)) =
             (poly:(real)list->real->real) [] [9];
      !(h:real).
          (poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real) [(h:real)]
          ==> (!(a:real).
                   (order:real->(real)list->num) (a:real)
                   (p:(real)list) =
                   0 \/
                   (order:real->(real)list->num) (a:real)
                   (p:(real)list) =
                   1) =
              (!(a:real).
                   ~((poly:(real)list->real->real) (p:(real)list)
                     (a:real) =
                     (real_of_num:num->real)0 /\
                     (poly:(real)list->real->real) [] (a:real) =
                     (real_of_num:num->real)0)) [10]
      proof
        let h be real;
        (poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real) [(h:real)]
        ==> (poly:(real)list->real->real) (p:(real)list) =
            (poly:(real)list->real->real) [(h:real)]
        ==> (!(a:real).
                 (order:real->(real)list->num) (a:real) (p:(real)list) =
                 0 \/
                 (order:real->(real)list->num) (a:real) (p:(real)list) =
                 1) =
            (!(a:real).
                 ~((poly:(real)list->real->real) (p:(real)list)
                   (a:real) =
                   (real_of_num:num->real)0 /\
                   (poly:(real)list->real->real) [] (a:real) =
                   (real_of_num:num->real)0)) [11]
        proof
          assume (poly:(real)list->real->real) (p:(real)list) =
                 (poly:(real)list->real->real) [(h:real)] [12];
          ~((h:real) = (real_of_num:num->real)0)
          ==> (!(a:real).
                   (order:real->(real)list->num) (a:real) [(h:real)] =
                   0 \/
                   (order:real->(real)list->num) (a:real) [(h:real)] =
                   1) =
              ~((h:real) = (real_of_num:num->real)0) [13]
          proof
            assume ~((h:real) = (real_of_num:num->real)0) [14];
            !(a:real).
                (order:real->(real)list->num) (a:real) [(h:real)] = 0 \/
                (order:real->(real)list->num) (a:real) [(h:real)] = 1 [15]
            proof
              let a be real;
              ((poly:(real)list->real->real) [(h:real)] (a:real) =
               (real_of_num:num->real)0) =
              ((poly:(real)list->real->real) [(h:real)] =
               (poly:(real)list->real->real) [] \/
               ~((order:real->(real)list->num) (a:real) [(h:real)] = 0))
              ==> (order:real->(real)list->num) (a:real) [(h:real)] = 0 [16]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [FUN_EQ_THM; poly; REAL_MUL_RZERO; REAL_ADD_RID]),9,12,14;
              (order:real->(real)list->num) (a:real) [(h:real)] = 0 [17]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "[h:real]"; parse_term "a:real"] ORDER_ROOT)),9,12,14,16;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ1_TAC),9,12,14,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),9,12,14,15;
          ~((poly:(real)list->real->real) [(h:real)] =
            (poly:(real)list->real->real) [])
          ==> (!(a:real).
                   (order:real->(real)list->num) (a:real) [(h:real)] =
                   0 \/
                   (order:real->(real)list->num) (a:real) [(h:real)] =
                   1) =
              (!(a:real).
                   ~((real_add:real->real->real) (h:real)
                     ((real_mul:real->real->real) (a:real)
                     ((real_of_num:num->real)0)) =
                     (real_of_num:num->real)0)) [18]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; poly; REAL_MUL_RZERO; REAL_ADD_RID]),9,12,13;
          ~((poly:(real)list->real->real) (p:(real)list) =
            (poly:(real)list->real->real) [])
          ==> (!(a:real).
                   (order:real->(real)list->num) (a:real) [(h:real)] =
                   0 \/
                   (order:real->(real)list->num) (a:real) [(h:real)] =
                   1) =
              (!(a:real).
                   ~((poly:(real)list->real->real) (p:(real)list)
                     (a:real) =
                     (real_of_num:num->real)0 /\
                     (poly:(real)list->real->real) [] (a:real) =
                     (real_of_num:num->real)0)) [19]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [poly]),9,12,18;
          (!(a:real).
               (order:real->(real)list->num) (a:real) [(h:real)] = 0 \/
               (order:real->(real)list->num) (a:real) [(h:real)] = 1) =
          (!(a:real).
               ~((poly:(real)list->real->real) (p:(real)list) (a:real) =
                 (real_of_num:num->real)0 /\
                 (poly:(real)list->real->real) [] (a:real) =
                 (real_of_num:num->real)0)) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(poly p = poly [])")),7,9,12,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> REWRITE_TAC [MATCH_MP ORDER_POLY th])),7,9,12,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (MP_TAC th))),7,9,11;
      (!(a:real).
           (order:real->(real)list->num) (a:real) (p:(real)list) = 0 \/
           (order:real->(real)list->num) (a:real) (p:(real)list) = 1) =
      (!(a:real).
           ~((poly:(real)list->real->real) (p:(real)list) (a:real) =
             (real_of_num:num->real)0 /\
             (poly:(real)list->real->real) [] (a:real) =
             (real_of_num:num->real)0)) [21] by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "h:real") MP_TAC)
     (MATCH_MP POLY_DIFF_ISZERO))),7,9,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),7,9,21;
    ~((poly:(real)list->real->real)
      ((poly_diff:(real)list->(real)list) (p:(real)list)) =
      (poly:(real)list->real->real) [])
    ==> (!(a:real).
             (order:real->(real)list->num) (a:real) (p:(real)list) = 0 \/
             (order:real->(real)list->num) (a:real) (p:(real)list) = 1) =
        (!(a:real).
             ~((poly:(real)list->real->real) (p:(real)list) (a:real) =
               (real_of_num:num->real)0 /\
               (poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
               (a:real) =
               (real_of_num:num->real)0)) [22]
    proof
      assume ~((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list)) =
               (poly:(real)list->real->real) []) [23];
      (!(a:real).
           (order:real->(real)list->num) (a:real) (p:(real)list) = 0 \/
           (order:real->(real)list->num) (a:real) (p:(real)list) =
           (SUC:num->num) 0) =
      (!(a:real).
           (order:real->(real)list->num) (a:real) (p:(real)list) = 0 \/
           (order:real->(real)list->num) (a:real)
           ((poly_diff:(real)list->(real)list) (p:(real)list)) =
           0) [24]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [ORDER_DIFF; SUC_INJ]),7,23;
      (!(a:real).
           (order:real->(real)list->num) (a:real) (p:(real)list) = 0 \/
           (order:real->(real)list->num) (a:real) (p:(real)list) = 1) =
      (!(a:real).
           ~((poly:(real)list->real->real) (p:(real)list) (a:real) =
             (real_of_num:num->real)0 /\
             (poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
             (a:real) =
             (real_of_num:num->real)0)) [25]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ORDER_ROOT; DE_MORGAN_THM; num_CONV (parse_term "1")]),7,23,24;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),7,23,25;
    (!(a:real).
         (order:real->(real)list->num) (a:real) (p:(real)list) = 0 \/
         (order:real->(real)list->num) (a:real) (p:(real)list) = 1) =
    (!(a:real).
         ~((poly:(real)list->real->real) (p:(real)list) (a:real) =
           (real_of_num:num->real)0 /\
           (poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
           (a:real) =
           (real_of_num:num->real)0)) [26]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC
  (parse_term
     "(poly:(real)list->real->real)\n((poly_diff:(real)list->(real)list) (p:(real)list)) =\n(poly:(real)list->real->real) []")),7,8,22;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),7,26;
  (~((poly:(real)list->real->real) (p:(real)list) =
     (poly:(real)list->real->real) []) /\
   (!(a:real).
        (order:real->(real)list->num) (a:real) (p:(real)list) = 0 \/
        (order:real->(real)list->num) (a:real) (p:(real)list) = 1)) =
  (!(a:real).
       ~((poly:(real)list->real->real) (p:(real)list) (a:real) =
         (real_of_num:num->real)0 /\
         (poly:(real)list->real->real)
         ((poly_diff:(real)list->(real)list) (p:(real)list))
         (a:real) =
         (real_of_num:num->real)0)) [27]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "poly p = poly []")),2,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [rsquarefree]),27;
|miz}));;

let RSQUAREFREE_DECOMP = Miz3_inline.prove
 (`!p a. rsquarefree p /\ (poly p a = &0)
         ==> ?q. (poly p = poly ([--a; &1] ** q)) /\
                 ~(poly q a = &0)`,
  ("@binding:Library/poly.ml:1094:4:RSQUAREFREE_DECOMP:0", {miz|!(p:(real)list) (a:real).
    (rsquarefree:(real)list->bool) (p:(real)list) /\
    (poly:(real)list->real->real) (p:(real)list) (a:real) =
    (real_of_num:num->real)0
    ==> (?(q:(real)list).
             (poly:(real)list->real->real) (p:(real)list) =
             (poly:(real)list->real->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (q:(real)list)) /\
             ~((poly:(real)list->real->real) (q:(real)list) (a:real) =
               (real_of_num:num->real)0)) [1]
proof
  let p be (real)list;
  let a be real;
  (poly:(real)list->real->real) (p:(real)list) (a:real) =
  (real_of_num:num->real)0
  ==> (!(a:real).
           (order:real->(real)list->num) (a:real) (p:(real)list) = 0 \/
           (order:real->(real)list->num) (a:real) (p:(real)list) = 1)
  ==> ~((poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real) [])
  ==> (?(q:(real)list).
           (poly:(real)list->real->real) (p:(real)list) =
           (poly:(real)list->real->real)
           ((poly_mul:(real)list->(real)list->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           (q:(real)list)) /\
           ~((poly:(real)list->real->real) (q:(real)list) (a:real) =
             (real_of_num:num->real)0)) [2]
  proof
    assume (poly:(real)list->real->real) (p:(real)list) (a:real) =
           (real_of_num:num->real)0 [3];
    assume !(a:real).
               (order:real->(real)list->num) (a:real) (p:(real)list) =
               0 \/
               (order:real->(real)list->num) (a:real) (p:(real)list) =
               1 [4];
    assume ~((poly:(real)list->real->real) (p:(real)list) =
             (poly:(real)list->real->real) []) [5];
    !(q:(real)list).
        (poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real)
        ((poly_mul:(real)list->(real)list->(real)list)
         ((poly_exp:(real)list->num->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         ((order:real->(real)list->num) (a:real) (p:(real)list)))
        (q:(real)list)) /\
        ~(poly_divides:(real)list->(real)list->bool)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         (q:(real)list)
        ==> (?(q:(real)list).
                 (poly:(real)list->real->real) (p:(real)list) =
                 (poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (q:(real)list)) /\
                 ~((poly:(real)list->real->real) (q:(real)list)
                   (a:real) =
                   (real_of_num:num->real)0)) [6]
    proof
      let q be (real)list;
      (order:real->(real)list->num) (a:real) (p:(real)list) = 0
      ==> (poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real) [] \/
          ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0)
      ==> (poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list)
           ((poly_exp:(real)list->num->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           ((order:real->(real)list->num) (a:real) (p:(real)list)))
          (q:(real)list)) /\
          ~(poly_divides:(real)list->(real)list->bool)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           (q:(real)list)
      ==> (?(q:(real)list).
               (poly:(real)list->real->real) (p:(real)list) =
               (poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               (q:(real)list)) /\
               ~((poly:(real)list->real->real) (q:(real)list) (a:real) =
                 (real_of_num:num->real)0)) [7]
      proof
        assume (order:real->(real)list->num) (a:real) (p:(real)list) =
               0 [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8;
      (order:real->(real)list->num) (a:real) (p:(real)list) = 1
      ==> (poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real) [] \/
          ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0)
      ==> (poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list)
           ((poly_exp:(real)list->num->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           ((order:real->(real)list->num) (a:real) (p:(real)list)))
          (q:(real)list)) /\
          ~(poly_divides:(real)list->(real)list->bool)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           (q:(real)list)
      ==> (?(q:(real)list).
               (poly:(real)list->real->real) (p:(real)list) =
               (poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               (q:(real)list)) /\
               ~((poly:(real)list->real->real) (q:(real)list) (a:real) =
                 (real_of_num:num->real)0)) [9]
      proof
        assume (order:real->(real)list->num) (a:real) (p:(real)list) =
               1 [10];
        ~(poly_divides:(real)list->(real)list->bool)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         (q:(real)list)
        ==> (order:real->(real)list->num) (a:real) (p:(real)list) = 1
        ==> (poly:(real)list->real->real)
            ((poly_mul:(real)list->(real)list->(real)list)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             1)
            (q:(real)list))
            (a:real) =
            (real_of_num:num->real)0
        ==> (!(a:real).
                 (order:real->(real)list->num) (a:real) (p:(real)list) =
                 0 \/
                 (order:real->(real)list->num) (a:real) (p:(real)list) =
                 1)
        ==> ~((poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               1)
              (q:(real)list)) =
              (poly:(real)list->real->real) [])
        ==> (?(q':(real)list).
                 (poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  1)
                 (q:(real)list)) =
                 (poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (q':(real)list)) /\
                 ~((poly:(real)list->real->real) (q':(real)list)
                   (a:real) =
                   (real_of_num:num->real)0)) [11]
        proof
          assume ~(poly_divides:(real)list->(real)list->bool)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                  (q:(real)list) [12];
          assume (order:real->(real)list->num) (a:real) (p:(real)list) =
                 1 [13];
          assume (poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  ((poly_exp:(real)list->num->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  1)
                 (q:(real)list))
                 (a:real) =
                 (real_of_num:num->real)0 [14];
          assume !(a:real).
                     (order:real->(real)list->num) (a:real)
                     (p:(real)list) =
                     0 \/
                     (order:real->(real)list->num) (a:real)
                     (p:(real)list) =
                     1 [15];
          assume ~((poly:(real)list->real->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    ((poly_exp:(real)list->num->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                    1)
                   (q:(real)list)) =
                   (poly:(real)list->real->real) []) [16];
          !(x:real).
              (real_mul:real->real->real)
              ((poly:(real)list->real->real)
               ((poly_exp:(real)list->num->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               1)
              (x:real))
              ((poly:(real)list->real->real) (q:(real)list) (x:real)) =
              (real_mul:real->real->real)
              ((poly:(real)list->real->real)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              (x:real))
              ((poly:(real)list->real->real) (q:(real)list) (x:real)) [17]
          proof
            let x be real;
            (real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_neg:real->real) (a:real))
            ((real_mul:real->real->real) (x:real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((real_mul:real->real->real) (x:real)
            ((real_of_num:num->real)0)))))
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((real_mul:real->real->real) (x:real)
            ((real_of_num:num->real)0))) =
            (real_add:real->real->real)
            ((real_neg:real->real) (a:real))
            ((real_mul:real->real->real) (x:real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((real_mul:real->real->real) (x:real)
            ((real_of_num:num->real)0)))) [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),16,15,14,13,12;
            (real_mul:real->real->real)
            ((poly:(real)list->real->real)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (x:real))
            ((poly:(real)list->real->real) [(real_of_num:num->real)1]
            (x:real)) =
            (poly:(real)list->real->real)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (x:real) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [poly]),16,15,14,13,12,18;
            (poly:(real)list->real->real)
            ((poly_exp:(real)list->num->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            ((SUC:num->num) 0))
            (x:real) =
            (poly:(real)list->real->real)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (x:real) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [poly_exp; POLY_MUL]),16,15,14,13,12,19;
            (poly:(real)list->real->real)
            ((poly_exp:(real)list->num->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            1)
            (x:real) =
            (poly:(real)list->real->real)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (x:real) [21] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV LAND_CONV) RAND_CONV)
  [num_CONV (parse_term "1")]),16,15,14,13,12,20;
            (real_mul:real->real->real)
            ((poly:(real)list->real->real)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             1)
            (x:real)) =
            (real_mul:real->real->real)
            ((poly:(real)list->real->real)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            (x:real)) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),16,15,14,13,12,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_THM_TAC),16,15,14,13,12,22;
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list)
           ((poly_exp:(real)list->num->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           1)
          (q:(real)list)) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (q:(real)list)) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_MUL]),16,15,14,13,12,17;
          (poly:(real)list->real->real) (q:(real)list) (a:real) =
          (real_of_num:num->real)0
          ==> (F:bool) [24]
          proof
            assume (poly:(real)list->real->real) (q:(real)list)
                   (a:real) =
                   (real_of_num:num->real)0 [25];
            (q:(real)list) = []
            ==> (q:(real)list) = [] \/
                (?(q':(real)list).
                     (q:(real)list) =
                     (poly_mul:(real)list->(real)list->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                     (q':(real)list))
            ==> (?(q':(real)list).
                     (poly:(real)list->real->real) (q:(real)list) =
                     (poly:(real)list->real->real)
                     ((poly_mul:(real)list->(real)list->(real)list)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     (q':(real)list))) [26]
            proof
              assume (q:(real)list) = [] [27];
              !(x:real).
                  (poly:(real)list->real->real) [] (x:real) =
                  (poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  [])
                  (x:real) [28]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [POLY_MUL; poly; REAL_MUL_RZERO]),16,15,14,13,27;
              (poly:(real)list->real->real) [] =
              (poly:(real)list->real->real)
              ((poly_mul:(real)list->(real)list->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              []) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),16,15,14,13,27,28;
              ?(q':(real)list).
                  (poly:(real)list->real->real) [] =
                  (poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                  (q':(real)list)) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "[] : real list")),16,15,14,13,27,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,15,14,13,27,30;
            ~((q:(real)list) = [])
            ==> (q:(real)list) = [] \/
                (?(q':(real)list).
                     (q:(real)list) =
                     (poly_mul:(real)list->(real)list->(real)list)
                     [(real_neg:real->real) (a:real);
                      (real_of_num:num->real)1]
                     (q':(real)list))
            ==> (?(q':(real)list).
                     (poly:(real)list->real->real) (q:(real)list) =
                     (poly:(real)list->real->real)
                     ((poly_mul:(real)list->(real)list->(real)list)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     (q':(real)list))) [31]
            proof
              assume ~((q:(real)list) = []) [32];
              (?(q':(real)list).
                   (q:(real)list) =
                   (poly_mul:(real)list->(real)list->(real)list)
                   [(real_neg:real->real) (a:real);
                    (real_of_num:num->real)1]
                   (q':(real)list))
              ==> (?(q':(real)list).
                       (poly:(real)list->real->real) (q:(real)list) =
                       (poly:(real)list->real->real)
                       ((poly_mul:(real)list->(real)list->(real)list)
                        [(real_neg:real->real) (a:real);
                         (real_of_num:num->real)1]
                       (q':(real)list))) [33]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC []),16,15,14,13,32;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,15,14,13,32,33;
            (q:(real)list) = [] \/
            (?(q':(real)list).
                 (q:(real)list) =
                 (poly_mul:(real)list->(real)list->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                 (q':(real)list))
            ==> (?(q':(real)list).
                     (poly:(real)list->real->real) (q:(real)list) =
                     (poly:(real)list->real->real)
                     ((poly_mul:(real)list->(real)list->(real)list)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     (q':(real)list))) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "q:real list = []")),16,15,14,13,26,31;
            (poly:(real)list->real->real) (q:(real)list) (a:real) =
            (real_of_num:num->real)0
            ==> (?(q':(real)list).
                     (poly:(real)list->real->real) (q:(real)list) =
                     (poly:(real)list->real->real)
                     ((poly_mul:(real)list->(real)list->(real)list)
                      [(real_neg:real->real) (a:real);
                       (real_of_num:num->real)1]
                     (q':(real)list))) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [POLY_LINEAR_DIVIDES]),16,15,14,13,34;
            ?(q':(real)list).
                (poly:(real)list->real->real) (q:(real)list) =
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 [(real_neg:real->real) (a:real);
                  (real_of_num:num->real)1]
                (q':(real)list)) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "poly q a = &0")),16,15,14,13,25,35;
            ~(poly_divides:(real)list->(real)list->bool)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (q:(real)list)
            ==> (F:bool) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),16,15,14,13,25,36;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "~(poly_divides:(real)list->(real)list->bool)\n [(real_neg:real->real) (a:real); (real_of_num:num->real)1]\n (q:(real)list)")),16,15,14,13,12,25,37;
          ~((poly:(real)list->real->real) (q:(real)list) (a:real) =
            (real_of_num:num->real)0) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),16,15,14,13,12,24;
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list)
           ((poly_exp:(real)list->num->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           1)
          (q:(real)list)) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
          (q:(real)list)) /\
          ~((poly:(real)list->real->real) (q:(real)list) (a:real) =
            (real_of_num:num->real)0) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),16,15,14,13,12,23,38;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "q:real list")),16,15,14,13,12,39;
        (poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real)
        ((poly_mul:(real)list->(real)list->(real)list)
         ((poly_exp:(real)list->num->(real)list)
          [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         1)
        (q:(real)list)) /\
        ~(poly_divides:(real)list->(real)list->bool)
         [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
         (q:(real)list)
        ==> (?(q:(real)list).
                 (poly:(real)list->real->real) (p:(real)list) =
                 (poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (q:(real)list)) /\
                 ~((poly:(real)list->real->real) (q:(real)list)
                   (a:real) =
                   (real_of_num:num->real)0)) [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)),5,4,3,10,11;
        ~(1 = 0)
        ==> (poly:(real)list->real->real) (p:(real)list) =
            (poly:(real)list->real->real)
            ((poly_mul:(real)list->(real)list->(real)list)
             ((poly_exp:(real)list->num->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             1)
            (q:(real)list)) /\
            ~(poly_divides:(real)list->(real)list->bool)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (q:(real)list)
        ==> (?(q:(real)list).
                 (poly:(real)list->real->real) (p:(real)list) =
                 (poly:(real)list->real->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  [(real_neg:real->real) (a:real);
                   (real_of_num:num->real)1]
                 (q:(real)list)) /\
                 ~((poly:(real)list->real->real) (q:(real)list)
                   (a:real) =
                   (real_of_num:num->real)0)) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ARITH]),5,4,3,10,40;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,41;
      (poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) [] \/
      ~((order:real->(real)list->num) (a:real) (p:(real)list) = 0)
      ==> (poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list)
           ((poly_exp:(real)list->num->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           ((order:real->(real)list->num) (a:real) (p:(real)list)))
          (q:(real)list)) /\
          ~(poly_divides:(real)list->(real)list->bool)
           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           (q:(real)list)
      ==> (?(q:(real)list).
               (poly:(real)list->real->real) (p:(real)list) =
               (poly:(real)list->real->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                [(real_neg:real->real) (a:real);
                 (real_of_num:num->real)1]
               (q:(real)list)) /\
               ~((poly:(real)list->real->real) (q:(real)list) (a:real) =
                 (real_of_num:num->real)0)) [42]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (FIRST_ASSUM ((o) DISJ_CASES_TAC (SPEC (parse_term "a:real")))),5,4,3,7,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [ORDER_ROOT]))),5,4,3,42;
    (!(a:real).
         ?(q:(real)list).
             (poly:(real)list->real->real) (p:(real)list) =
             (poly:(real)list->real->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              ((poly_exp:(real)list->num->(real)list)
               [(real_neg:real->real) (a:real);
                (real_of_num:num->real)1]
              ((order:real->(real)list->num) (a:real) (p:(real)list)))
             (q:(real)list)) /\
             ~(poly_divides:(real)list->(real)list->bool)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
              (q:(real)list))
    ==> (?(q:(real)list).
             (poly:(real)list->real->real) (p:(real)list) =
             (poly:(real)list->real->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
             (q:(real)list)) /\
             ~((poly:(real)list->real->real) (q:(real)list) (a:real) =
               (real_of_num:num->real)0)) [43] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "q:real list") MP_TAC)
     (SPEC (parse_term "a:real")))),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP ORDER_DECOMP))),5,4,3,43;
  (~((poly:(real)list->real->real) (p:(real)list) =
     (poly:(real)list->real->real) []) /\
   (!(a:real).
        (order:real->(real)list->num) (a:real) (p:(real)list) = 0 \/
        (order:real->(real)list->num) (a:real) (p:(real)list) = 1)) /\
  (poly:(real)list->real->real) (p:(real)list) (a:real) =
  (real_of_num:num->real)0
  ==> (?(q:(real)list).
           (poly:(real)list->real->real) (p:(real)list) =
           (poly:(real)list->real->real)
           ((poly_mul:(real)list->(real)list->(real)list)
            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
           (q:(real)list)) /\
           ~((poly:(real)list->real->real) (q:(real)list) (a:real) =
             (real_of_num:num->real)0)) [44]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [rsquarefree]),44;
|miz}));;

let POLY_SQUAREFREE_DECOMP = Miz3_inline.prove
 (`!p q d e r s.
        ~(poly (diff p) = poly []) /\
        (poly p = poly (q ** d)) /\
        (poly (diff p) = poly (e ** d)) /\
        (poly d = poly (r ** p ++ s ** diff p))
        ==> rsquarefree q /\ (!a. (poly q a = &0) <=> (poly p a = &0))`,
  ("@binding:Library/poly.ml:1120:4:POLY_SQUAREFREE_DECOMP:0", {miz|!(p:(real)list) (q:(real)list) (d:(real)list) 
    (e:(real)list) (r:(real)list) (s:(real)list).
    ~((poly:(real)list->real->real)
      ((poly_diff:(real)list->(real)list) (p:(real)list)) =
      (poly:(real)list->real->real) []) /\
    (poly:(real)list->real->real) (p:(real)list) =
    (poly:(real)list->real->real)
    ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
    (d:(real)list)) /\
    (poly:(real)list->real->real)
    ((poly_diff:(real)list->(real)list) (p:(real)list)) =
    (poly:(real)list->real->real)
    ((poly_mul:(real)list->(real)list->(real)list) (e:(real)list)
    (d:(real)list)) /\
    (poly:(real)list->real->real) (d:(real)list) =
    (poly:(real)list->real->real)
    ((poly_add:(real)list->(real)list->(real)list)
     ((poly_mul:(real)list->(real)list->(real)list) (r:(real)list)
     (p:(real)list))
    ((poly_mul:(real)list->(real)list->(real)list) (s:(real)list)
    ((poly_diff:(real)list->(real)list) (p:(real)list))))
    ==> (rsquarefree:(real)list->bool) (q:(real)list) /\
        (!(a:real).
             ((poly:(real)list->real->real) (q:(real)list) (a:real) =
              (real_of_num:num->real)0) =
             (poly:(real)list->real->real) (p:(real)list) (a:real) =
             (real_of_num:num->real)0) [1]
proof
  !(e:(real)list) (d:(real)list) (r:(real)list) 
      (s:(real)list) (q:(real)list) (p:(real)list).
      ~((poly:(real)list->real->real)
        ((poly_diff:(real)list->(real)list) (p:(real)list)) =
        (poly:(real)list->real->real) []) /\
      (poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real)
      ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
      (d:(real)list)) /\
      (poly:(real)list->real->real)
      ((poly_diff:(real)list->(real)list) (p:(real)list)) =
      (poly:(real)list->real->real)
      ((poly_mul:(real)list->(real)list->(real)list) (e:(real)list)
      (d:(real)list)) /\
      (poly:(real)list->real->real) (d:(real)list) =
      (poly:(real)list->real->real)
      ((poly_add:(real)list->(real)list->(real)list)
       ((poly_mul:(real)list->(real)list->(real)list) (r:(real)list)
       (p:(real)list))
      ((poly_mul:(real)list->(real)list->(real)list) (s:(real)list)
      ((poly_diff:(real)list->(real)list) (p:(real)list))))
      ==> (rsquarefree:(real)list->bool) (q:(real)list) /\
          (!(a:real).
               ((poly:(real)list->real->real) (q:(real)list) (a:real) =
                (real_of_num:num->real)0) =
               (poly:(real)list->real->real) (p:(real)list) (a:real) =
               (real_of_num:num->real)0) [2]
  proof
    let e d r s q p be (real)list;
    (!(a:real).
         (order:real->(real)list->num) (a:real) (q:(real)list) =
         (if (order:real->(real)list->num) (a:real) (p:(real)list) = 0
          then 0
          else 1))
    ==> ~((poly:(real)list->real->real)
          ((poly_diff:(real)list->(real)list) (p:(real)list)) =
          (poly:(real)list->real->real) []) /\
        (poly:(real)list->real->real) (p:(real)list) =
        (poly:(real)list->real->real)
        ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
        (d:(real)list)) /\
        (poly:(real)list->real->real)
        ((poly_diff:(real)list->(real)list) (p:(real)list)) =
        (poly:(real)list->real->real)
        ((poly_mul:(real)list->(real)list->(real)list) (e:(real)list)
        (d:(real)list)) /\
        (poly:(real)list->real->real) (d:(real)list) =
        (poly:(real)list->real->real)
        ((poly_add:(real)list->(real)list->(real)list)
         ((poly_mul:(real)list->(real)list->(real)list) (r:(real)list)
         (p:(real)list))
        ((poly_mul:(real)list->(real)list->(real)list) (s:(real)list)
        ((poly_diff:(real)list->(real)list) (p:(real)list))))
    ==> (rsquarefree:(real)list->bool) (q:(real)list) /\
        (!(a:real).
             ((poly:(real)list->real->real) (q:(real)list) (a:real) =
              (real_of_num:num->real)0) =
             (poly:(real)list->real->real) (p:(real)list) (a:real) =
             (real_of_num:num->real)0) [3]
    proof
      assume !(a:real).
                 (order:real->(real)list->num) (a:real) (q:(real)list) =
                 (if (order:real->(real)list->num) (a:real)
                     (p:(real)list) =
                     0
                  then 0
                  else 1) [4];
      ~((poly:(real)list->real->real)
        ((poly_diff:(real)list->(real)list) (p:(real)list)) =
        (poly:(real)list->real->real) [])
      ==> (poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
          (d:(real)list)) /\
          (poly:(real)list->real->real)
          ((poly_diff:(real)list->(real)list) (p:(real)list)) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list) (e:(real)list)
          (d:(real)list)) /\
          (poly:(real)list->real->real) (d:(real)list) =
          (poly:(real)list->real->real)
          ((poly_add:(real)list->(real)list->(real)list)
           ((poly_mul:(real)list->(real)list->(real)list)
            (r:(real)list)
           (p:(real)list))
          ((poly_mul:(real)list->(real)list->(real)list) (s:(real)list)
          ((poly_diff:(real)list->(real)list) (p:(real)list))))
      ==> (rsquarefree:(real)list->bool) (q:(real)list) /\
          (!(a:real).
               ((poly:(real)list->real->real) (q:(real)list) (a:real) =
                (real_of_num:num->real)0) =
               (poly:(real)list->real->real) (p:(real)list) (a:real) =
               (real_of_num:num->real)0) [5]
      proof
        assume ~((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list)) =
                 (poly:(real)list->real->real) []) [6];
        ~((poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real) []) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [POLY_DIFF_ZERO]),4,6;
        ~((poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real) [])
        ==> (poly:(real)list->real->real) (p:(real)list) =
            (poly:(real)list->real->real)
            ((poly_mul:(real)list->(real)list->(real)list)
             (q:(real)list)
            (d:(real)list)) /\
            (poly:(real)list->real->real)
            ((poly_diff:(real)list->(real)list) (p:(real)list)) =
            (poly:(real)list->real->real)
            ((poly_mul:(real)list->(real)list->(real)list)
             (e:(real)list)
            (d:(real)list)) /\
            (poly:(real)list->real->real) (d:(real)list) =
            (poly:(real)list->real->real)
            ((poly_add:(real)list->(real)list->(real)list)
             ((poly_mul:(real)list->(real)list->(real)list)
              (r:(real)list)
             (p:(real)list))
            ((poly_mul:(real)list->(real)list->(real)list)
             (s:(real)list)
            ((poly_diff:(real)list->(real)list) (p:(real)list))))
        ==> (rsquarefree:(real)list->bool) (q:(real)list) /\
            (!(a:real).
                 ((poly:(real)list->real->real) (q:(real)list) (a:real) =
                  (real_of_num:num->real)0) =
                 (poly:(real)list->real->real) (p:(real)list) (a:real) =
                 (real_of_num:num->real)0) [8]
        proof
          assume ~((poly:(real)list->real->real) (p:(real)list) =
                   (poly:(real)list->real->real) []) [9];
          (poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
          (d:(real)list))
          ==> (rsquarefree:(real)list->bool) (q:(real)list) /\
              (!(a:real).
                   ((poly:(real)list->real->real) (q:(real)list)
                    (a:real) =
                    (real_of_num:num->real)0) =
                   (poly:(real)list->real->real) (p:(real)list)
                   (a:real) =
                   (real_of_num:num->real)0) [10]
          proof
            assume (poly:(real)list->real->real) (p:(real)list) =
                   (poly:(real)list->real->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    (q:(real)list)
                   (d:(real)list)) [11];
            ~((poly:(real)list->real->real) (p:(real)list) =
              (poly:(real)list->real->real) [])
            ==> ~((poly:(real)list->real->real)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   (q:(real)list)
                  (d:(real)list)) =
                  (poly:(real)list->real->real) [])
            ==> (rsquarefree:(real)list->bool) (q:(real)list) /\
                (!(a:real).
                     ((poly:(real)list->real->real) (q:(real)list)
                      (a:real) =
                      (real_of_num:num->real)0) =
                     (poly:(real)list->real->real)
                     ((poly_mul:(real)list->(real)list->(real)list)
                      (q:(real)list)
                     (d:(real)list))
                     (a:real) =
                     (real_of_num:num->real)0) [12]
            proof
              assume ~((poly:(real)list->real->real) (p:(real)list) =
                       (poly:(real)list->real->real) []) [13];
              ~((poly:(real)list->real->real) (d:(real)list) =
                (poly:(real)list->real->real) [])
              ==> ~((poly:(real)list->real->real) (q:(real)list) =
                    (poly:(real)list->real->real) [])
              ==> (rsquarefree:(real)list->bool) (q:(real)list) /\
                  (!(a:real).
                       ((poly:(real)list->real->real) (q:(real)list)
                        (a:real) =
                        (real_of_num:num->real)0) =
                       (poly:(real)list->real->real)
                       ((poly_mul:(real)list->(real)list->(real)list)
                        (q:(real)list)
                       (d:(real)list))
                       (a:real) =
                       (real_of_num:num->real)0) [14]
              proof
                assume ~((poly:(real)list->real->real) (d:(real)list) =
                         (poly:(real)list->real->real) []) [15];
                assume ~((poly:(real)list->real->real) (q:(real)list) =
                         (poly:(real)list->real->real) []) [16];
                !(a:real).
                    (if (order:real->(real)list->num) (a:real)
                        (p:(real)list) =
                        0
                     then 0
                     else 1) =
                    0 \/
                    (if (order:real->(real)list->num) (a:real)
                        (p:(real)list) =
                        0
                     then 0
                     else 1) =
                    1 [17]
                proof
                  let a be real;
                  (order:real->(real)list->num) (a:real) (p:(real)list) =
                  0
                  ==> 0 = 0 \/ 0 = 1 [18]
                  proof
                    assume (order:real->(real)list->num) (a:real)
                           (p:(real)list) =
                           0 [19];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [ARITH]),4,6,13,16,15,19;
                  ~((order:real->(real)list->num) (a:real)
                    (p:(real)list) =
                    0)
                  ==> 1 = 0 \/ 1 = 1 [20]
                  proof
                    assume ~((order:real->(real)list->num) (a:real)
                             (p:(real)list) =
                             0) [21];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [ARITH]),4,6,13,16,15,21;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,6,13,16,15,18,20;
                !(a:real).
                    ~((if (order:real->(real)list->num) (a:real)
                          (p:(real)list) =
                          0
                       then 0
                       else 1) =
                      0) =
                    ~((order:real->(real)list->num) (a:real)
                      (p:(real)list) =
                      0) [22]
                proof
                  let a be real;
                  (order:real->(real)list->num) (a:real) (p:(real)list) =
                  0
                  ==> ~(0 = 0) = ~(T:bool) [23]
                  proof
                    assume (order:real->(real)list->num) (a:real) (p:(real)list) =
                           0 [24];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [ARITH]),4,6,13,16,15,24;
                  ~((order:real->(real)list->num) (a:real)
                    (p:(real)list) =
                    0)
                  ==> ~(1 = 0) = ~(F:bool) [25]
                  proof
                    assume ~((order:real->(real)list->num) (a:real)
                             (p:(real)list) =
                             0) [26];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [ARITH]),4,6,13,16,15,26;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,6,13,16,15,23,25;
                (!(a:real).
                     (if (order:real->(real)list->num) (a:real)
                         (p:(real)list) =
                         0
                      then 0
                      else 1) =
                     0 \/
                     (if (order:real->(real)list->num) (a:real)
                         (p:(real)list) =
                         0
                      then 0
                      else 1) =
                     1) /\
                (!(a:real).
                     ~((if (order:real->(real)list->num) (a:real)
                           (p:(real)list) =
                           0
                        then 0
                        else 1) =
                       0) =
                     ~((order:real->(real)list->num) (a:real)
                       (p:(real)list) =
                       0)) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),4,6,13,16,15,17,22;
                (rsquarefree:(real)list->bool) (q:(real)list) /\
                (!(a:real).
                     ((poly:(real)list->real->real) (q:(real)list)
                      (a:real) =
                      (real_of_num:num->real)0) =
                     (poly:(real)list->real->real) (p:(real)list)
                     (a:real) =
                     (real_of_num:num->real)0) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [rsquarefree; ORDER_ROOT]),4,6,13,16,15,27;
                (poly:(real)list->real->real) (p:(real)list) =
                (poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 (q:(real)list)
                (d:(real)list))
                ==> (rsquarefree:(real)list->bool) (q:(real)list) /\
                    (!(a:real).
                         ((poly:(real)list->real->real) (q:(real)list)
                          (a:real) =
                          (real_of_num:num->real)0) =
                         (poly:(real)list->real->real)
                         ((poly_mul:(real)list->(real)list->(real)list)
                          (q:(real)list)
                         (d:(real)list))
                         (a:real) =
                         (real_of_num:num->real)0) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),4,6,13,16,15,28;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "poly p = poly (q ** d)")),4,6,11,13,16,15,29;
              ~((poly:(real)list->real->real) (q:(real)list) =
                (poly:(real)list->real->real) []) /\
              ~((poly:(real)list->real->real) (d:(real)list) =
                (poly:(real)list->real->real) [])
              ==> (rsquarefree:(real)list->bool) (q:(real)list) /\
                  (!(a:real).
                       ((poly:(real)list->real->real) (q:(real)list)
                        (a:real) =
                        (real_of_num:num->real)0) =
                       (poly:(real)list->real->real)
                       ((poly_mul:(real)list->(real)list->(real)list)
                        (q:(real)list)
                       (d:(real)list))
                       (a:real) =
                       (real_of_num:num->real)0) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),4,6,11,13,14;
              ~((poly:(real)list->real->real)
                ((poly_mul:(real)list->(real)list->(real)list)
                 (q:(real)list)
                (d:(real)list)) =
                (poly:(real)list->real->real) [])
              ==> (rsquarefree:(real)list->bool) (q:(real)list) /\
                  (!(a:real).
                       ((poly:(real)list->real->real) (q:(real)list)
                        (a:real) =
                        (real_of_num:num->real)0) =
                       (poly:(real)list->real->real)
                       ((poly_mul:(real)list->(real)list->(real)list)
                        (q:(real)list)
                       (d:(real)list))
                       (a:real) =
                       (real_of_num:num->real)0) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [POLY_ENTIRE; DE_MORGAN_THM]),4,6,11,13,30;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,11,13,31;
            ~((poly:(real)list->real->real) (p:(real)list) =
              (poly:(real)list->real->real) [])
            ==> ~((poly:(real)list->real->real) (p:(real)list) =
                  (poly:(real)list->real->real) [])
            ==> (rsquarefree:(real)list->bool) (q:(real)list) /\
                (!(a:real).
                     ((poly:(real)list->real->real) (q:(real)list)
                      (a:real) =
                      (real_of_num:num->real)0) =
                     (poly:(real)list->real->real) (p:(real)list)
                     (a:real) =
                     (real_of_num:num->real)0) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (ASM_REWRITE_TAC []) (ASSUME_TAC th))),4,6,11,12;
            ~((poly:(real)list->real->real) (p:(real)list) =
              (poly:(real)list->real->real) [])
            ==> (rsquarefree:(real)list->bool) (q:(real)list) /\
                (!(a:real).
                     ((poly:(real)list->real->real) (q:(real)list)
                      (a:real) =
                      (real_of_num:num->real)0) =
                     (poly:(real)list->real->real) (p:(real)list)
                     (a:real) =
                     (real_of_num:num->real)0) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (MP_TAC th) (MP_TAC th))),4,6,11,32;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(poly p = poly [])")),4,6,9,11,33;
          (poly:(real)list->real->real) (p:(real)list) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list) (q:(real)list)
          (d:(real)list)) /\
          (poly:(real)list->real->real)
          ((poly_diff:(real)list->(real)list) (p:(real)list)) =
          (poly:(real)list->real->real)
          ((poly_mul:(real)list->(real)list->(real)list) (e:(real)list)
          (d:(real)list)) /\
          (poly:(real)list->real->real) (d:(real)list) =
          (poly:(real)list->real->real)
          ((poly_add:(real)list->(real)list->(real)list)
           ((poly_mul:(real)list->(real)list->(real)list)
            (r:(real)list)
           (p:(real)list))
          ((poly_mul:(real)list->(real)list->(real)list) (s:(real)list)
          ((poly_diff:(real)list->(real)list) (p:(real)list))))
          ==> (rsquarefree:(real)list->bool) (q:(real)list) /\
              (!(a:real).
                   ((poly:(real)list->real->real) (q:(real)list)
                    (a:real) =
                    (real_of_num:num->real)0) =
                   (poly:(real)list->real->real) (p:(real)list)
                   (a:real) =
                   (real_of_num:num->real)0) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC CONJUNCT1)),4,6,9,10;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,6,9,34;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "~(poly p = poly [])") ASSUME_TAC),4,6,7,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC th)
       (ASSUME_TAC (MATCH_MP POLY_SQUAREFREE_DECOMP_ORDER th)))),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Normalization of a polynomial.                                            *)
(* ------------------------------------------------------------------------- *)

let normalize = new_recursive_definition list_RECURSION
  `(normalize [] = []) /\
   (normalize (CONS h t) =
      if normalize t = [] then if h = &0 then [] else [h]
                          else CONS h (normalize t))`;;

let POLY_NORMALIZE = Miz3_inline.prove
 (`!p. poly (normalize p) = poly p`,
  ("@binding:Library/poly.ml:1153:4:POLY_NORMALIZE:0", {miz|!(p:(real)list).
    (poly:(real)list->real->real)
    ((normalize:(real)list->(real)list) (p:(real)list)) =
    (poly:(real)list->real->real) (p:(real)list) [1]
proof
  (poly:(real)list->real->real) ((normalize:(real)list->(real)list) []) =
  (poly:(real)list->real->real) [] [2] by REWRITE_TAC [normalize; poly];
  !(h:real) (t:(real)list).
      (poly:(real)list->real->real)
      ((normalize:(real)list->(real)list) (t:(real)list)) =
      (poly:(real)list->real->real) (t:(real)list)
      ==> (poly:(real)list->real->real)
          ((normalize:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
          (poly:(real)list->real->real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) [3]
  proof
    let h be real;
    let t be (real)list;
    assume (poly:(real)list->real->real)
           ((normalize:(real)list->(real)list) (t:(real)list)) =
           (poly:(real)list->real->real) (t:(real)list) [4];
    (h:real) = (real_of_num:num->real)0
    ==> (poly:(real)list->real->real)
        (if (normalize:(real)list->(real)list) (t:(real)list) = []
         then if (h:real) = (real_of_num:num->real)0
              then []
              else [(h:real)]
         else (CONS:real->(real)list->(real)list) (h:real)
              ((normalize:(real)list->(real)list) (t:(real)list))) =
        (poly:(real)list->real->real)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) [5]
    proof
      assume (h:real) = (real_of_num:num->real)0 [6];
      (normalize:(real)list->(real)list) (t:(real)list) = []
      ==> (poly:(real)list->real->real) [] =
          (poly:(real)list->real->real)
          ((CONS:real->(real)list->(real)list)
           ((real_of_num:num->real)0)
          (t:(real)list)) [7]
      proof
        assume (normalize:(real)list->(real)list) (t:(real)list) = [] [8];
        !(x:real).
            (real_of_num:num->real)0 =
            (real_add:real->real->real) ((real_of_num:num->real)0)
            ((real_mul:real->real->real) (x:real)
            ((real_of_num:num->real)0)) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_MUL_RZERO; REAL_ADD_LID]),6,8;
        !(x:real).
            (real_of_num:num->real)0 =
            (real_add:real->real->real) ((real_of_num:num->real)0)
            ((real_mul:real->real->real) (x:real)
            ((poly:(real)list->real->real)
             ((normalize:(real)list->(real)list) (t:(real)list))
            (x:real))) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [poly]),6,8,9;
        (poly:(real)list->real->real)
        ((normalize:(real)list->(real)list) (t:(real)list)) =
        (poly:(real)list->real->real) (t:(real)list)
        ==> (!(x:real).
                 (real_of_num:num->real)0 =
                 (real_add:real->real->real) ((real_of_num:num->real)0)
                 ((real_mul:real->real->real) (x:real)
                 ((poly:(real)list->real->real) (t:(real)list)
                 (x:real)))) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),6,8,10;
        !(x:real).
            (real_of_num:num->real)0 =
            (real_add:real->real->real) ((real_of_num:num->real)0)
            ((real_mul:real->real->real) (x:real)
            ((poly:(real)list->real->real) (t:(real)list) (x:real))) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "poly (normalize t) = poly t")),4,6,8,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [poly; FUN_EQ_THM]),4,6,8,12;
      ~((normalize:(real)list->(real)list) (t:(real)list) = [])
      ==> (poly:(real)list->real->real)
          ((CONS:real->(real)list->(real)list)
           ((real_of_num:num->real)0)
          ((normalize:(real)list->(real)list) (t:(real)list))) =
          (poly:(real)list->real->real)
          ((CONS:real->(real)list->(real)list)
           ((real_of_num:num->real)0)
          (t:(real)list)) [13]
      proof
        assume ~((normalize:(real)list->(real)list) (t:(real)list) =
                 []) [14];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [poly; FUN_EQ_THM]),4,6,14;
      (poly:(real)list->real->real)
      (if (normalize:(real)list->(real)list) (t:(real)list) = []
       then []
       else (CONS:real->(real)list->(real)list)
            ((real_of_num:num->real)0)
            ((normalize:(real)list->(real)list) (t:(real)list))) =
      (poly:(real)list->real->real)
      ((CONS:real->(real)list->(real)list) ((real_of_num:num->real)0)
      (t:(real)list)) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,6,7,13;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,6,15;
    ~((h:real) = (real_of_num:num->real)0)
    ==> (poly:(real)list->real->real)
        (if (normalize:(real)list->(real)list) (t:(real)list) = []
         then if (h:real) = (real_of_num:num->real)0
              then []
              else [(h:real)]
         else (CONS:real->(real)list->(real)list) (h:real)
              ((normalize:(real)list->(real)list) (t:(real)list))) =
        (poly:(real)list->real->real)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) [16]
    proof
      assume ~((h:real) = (real_of_num:num->real)0) [17];
      (normalize:(real)list->(real)list) (t:(real)list) = []
      ==> (poly:(real)list->real->real) [(h:real)] =
          (poly:(real)list->real->real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) [18]
      proof
        assume (normalize:(real)list->(real)list) (t:(real)list) = [] [19];
        !(x:real).
            (real_add:real->real->real) (h:real)
            ((real_mul:real->real->real) (x:real)
            ((real_of_num:num->real)0)) =
            (real_add:real->real->real) (h:real)
            ((real_mul:real->real->real) (x:real)
            ((poly:(real)list->real->real)
             ((normalize:(real)list->(real)list) (t:(real)list))
            (x:real))) [20]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [poly]),17,19;
        (poly:(real)list->real->real)
        ((normalize:(real)list->(real)list) (t:(real)list)) =
        (poly:(real)list->real->real) (t:(real)list)
        ==> (!(x:real).
                 (real_add:real->real->real) (h:real)
                 ((real_mul:real->real->real) (x:real)
                 ((real_of_num:num->real)0)) =
                 (real_add:real->real->real) (h:real)
                 ((real_mul:real->real->real) (x:real)
                 ((poly:(real)list->real->real) (t:(real)list)
                 (x:real)))) [21]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),17,19,20;
        !(x:real).
            (real_add:real->real->real) (h:real)
            ((real_mul:real->real->real) (x:real)
            ((real_of_num:num->real)0)) =
            (real_add:real->real->real) (h:real)
            ((real_mul:real->real->real) (x:real)
            ((poly:(real)list->real->real) (t:(real)list) (x:real))) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "poly (normalize t) = poly t")),4,17,19,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [poly; FUN_EQ_THM]),4,17,19,22;
      ~((normalize:(real)list->(real)list) (t:(real)list) = [])
      ==> (poly:(real)list->real->real)
          ((CONS:real->(real)list->(real)list) (h:real)
          ((normalize:(real)list->(real)list) (t:(real)list))) =
          (poly:(real)list->real->real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) [23]
      proof
        assume ~((normalize:(real)list->(real)list) (t:(real)list) =
                 []) [24];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [poly; FUN_EQ_THM]),4,17,24;
      (poly:(real)list->real->real)
      (if (normalize:(real)list->(real)list) (t:(real)list) = []
       then [(h:real)]
       else (CONS:real->(real)list->(real)list) (h:real)
            ((normalize:(real)list->(real)list) (t:(real)list))) =
      (poly:(real)list->real->real)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) [25]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,17,18,23;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,17,25;
    (poly:(real)list->real->real)
    (if (normalize:(real)list->(real)list) (t:(real)list) = []
     then if (h:real) = (real_of_num:num->real)0
          then []
          else [(h:real)]
     else (CONS:real->(real)list->(real)list) (h:real)
          ((normalize:(real)list->(real)list) (t:(real)list))) =
    (poly:(real)list->real->real)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) [26]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "h = &0")),4,5,16;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [normalize; poly]),4,26;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The degree of a polynomial.                                               *)
(* ------------------------------------------------------------------------- *)

let degree = new_definition
  `degree p = PRE(LENGTH(normalize p))`;;

let DEGREE_ZERO = Miz3_inline.prove
 (`!p. (poly p = poly []) ==> (degree p = 0)`,
  ("@binding:Library/poly.ml:1169:4:DEGREE_ZERO:0", {miz|!(p:(real)list).
    (poly:(real)list->real->real) (p:(real)list) =
    (poly:(real)list->real->real) []
    ==> (degree:(real)list->num) (p:(real)list) = 0 [1]
proof
  let p be (real)list;
  assume (poly:(real)list->real->real) (p:(real)list) =
         (poly:(real)list->real->real) [] [2];
  (ALL:(real->bool)->(real)list->bool)
  (\(c:real). (c:real) = (real_of_num:num->real)0)
  []
  ==> (normalize:(real)list->(real)list) [] = [] [3]
    from REWRITE_TAC [normalize; ALL];
  !(h:real) (t:(real)list).
      ((ALL:(real->bool)->(real)list->bool)
       (\(c:real). (c:real) = (real_of_num:num->real)0)
       (t:(real)list)
       ==> (normalize:(real)list->(real)list) (t:(real)list) = [])
      ==> (ALL:(real->bool)->(real)list->bool)
          (\(c:real). (c:real) = (real_of_num:num->real)0)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
      ==> (normalize:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
          [] [4]
  proof
    let h be real;
    let t be (real)list;
    assume (ALL:(real->bool)->(real)list->bool)
           (\(c:real). (c:real) = (real_of_num:num->real)0)
           (t:(real)list)
           ==> (normalize:(real)list->(real)list) (t:(real)list) = [] [5];
    (ALL:(real->bool)->(real)list->bool)
    (\(c:real). (c:real) = (real_of_num:num->real)0)
    (t:(real)list)
    ==> (h:real) = (real_of_num:num->real)0
    ==> (if (normalize:(real)list->(real)list) (t:(real)list) = []
         then if (h:real) = (real_of_num:num->real)0
              then []
              else [(h:real)]
         else (CONS:real->(real)list->(real)list) (h:real)
              ((normalize:(real)list->(real)list) (t:(real)list))) =
        [] [6]
    proof
      assume (ALL:(real->bool)->(real)list->bool)
             (\(c:real). (c:real) = (real_of_num:num->real)0)
             (t:(real)list) [7];
      assume (h:real) = (real_of_num:num->real)0 [8];
      (normalize:(real)list->(real)list) (t:(real)list) = [] [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,8,7,7;
      (if (normalize:(real)list->(real)list) (t:(real)list) = []
       then []
       else (CONS:real->(real)list->(real)list)
            ((real_of_num:num->real)0)
            ((normalize:(real)list->(real)list) (t:(real)list))) =
      [] [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN (parse_term "normalize t = []") (fun th -> REWRITE_TAC [th])),5,8,7,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,8,7,10;
    (h:real) = (real_of_num:num->real)0 /\
    (ALL:(real->bool)->(real)list->bool)
    (\(c:real). (c:real) = (real_of_num:num->real)0)
    (t:(real)list)
    ==> (if (normalize:(real)list->(real)list) (t:(real)list) = []
         then if (h:real) = (real_of_num:num->real)0
              then []
              else [(h:real)]
         else (CONS:real->(real)list->(real)list) (h:real)
              ((normalize:(real)list->(real)list) (t:(real)list))) =
        [] [11] by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [normalize; ALL]),5,11;
  !(p:(real)list).
      (ALL:(real->bool)->(real)list->bool)
      (\(c:real). (c:real) = (real_of_num:num->real)0)
      (p:(real)list)
      ==> (normalize:(real)list->(real)list) (p:(real)list) = [] [12]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
  !(p:(real)list).
      (poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) []
      ==> (normalize:(real)list->(real)list) (p:(real)list) = [] [13]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [POLY_ZERO]),12;
  (poly:(real)list->real->real) (p:(real)list) =
  (poly:(real)list->real->real) []
  ==> (normalize:(real)list->(real)list) (p:(real)list) = [] [14]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "p:real list"), (parse_term "p:real list"))),13;
  (normalize:(real)list->(real)list) (p:(real)list) = [] [15]
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),2,14;
  (PRE:num->num) ((LENGTH:(real)list->num) []) = 0 [16]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LENGTH; PRE]),2;
  (PRE:num->num)
  ((LENGTH:(real)list->num)
  ((normalize:(real)list->(real)list) (p:(real)list))) =
  0 [17]
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "normalize p = []") SUBST1_TAC),2,15,16;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [degree]),2,17;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Tidier versions of finiteness of roots.                                   *)
(* ------------------------------------------------------------------------- *)

let POLY_ROOTS_FINITE_SET = Miz3_inline.prove
 (`!p. ~(poly p = poly []) ==> FINITE { x | poly p x = &0}`,
  ("@binding:Library/poly.ml:1185:4:POLY_ROOTS_FINITE_SET:0", {miz|!(p:(real)list).
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) [])
    ==> (FINITE:(real->bool)->bool)
        {(x:real) | (poly:(real)list->real->real) (p:(real)list)
                    (x:real) =
                    (real_of_num:num->real)0} [1]
proof
  let p be (real)list;
  !(N:num).
      (?(i:num->real).
           !(x:real).
               (poly:(real)list->real->real) (p:(real)list) (x:real) =
               (real_of_num:num->real)0
               ==> (?(n:num).
                        (n:num) < (N:num) /\
                        (x:real) = (i:num->real) (n:num)))
      ==> (FINITE:(real->bool)->bool)
          {(x:real) | (poly:(real)list->real->real) (p:(real)list)
                      (x:real) =
                      (real_of_num:num->real)0} [2]
  proof
    let N be num;
    !(i:num->real).
        (!(x:real).
             (poly:(real)list->real->real) (p:(real)list) (x:real) =
             (real_of_num:num->real)0
             ==> (?(n:num).
                      (n:num) < (N:num) /\
                      (x:real) = (i:num->real) (n:num)))
        ==> (FINITE:(real->bool)->bool)
            {(x:real) | (poly:(real)list->real->real) (p:(real)list)
                        (x:real) =
                        (real_of_num:num->real)0} [3]
    proof
      let i be num->real;
      assume !(x:real).
                 (poly:(real)list->real->real) (p:(real)list) (x:real) =
                 (real_of_num:num->real)0
                 ==> (?(n:num).
                          (n:num) < (N:num) /\
                          (x:real) = (i:num->real) (n:num)) [4];
      {(x:real) | ?(n:num).
                      (n:num) < 0 /\ (x:real) = (i:num->real) (n:num)} =
      {} [5] from REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; LT];
      (FINITE:(real->bool)->bool)
      {(x:real) | ?(n:num).
                      (n:num) < 0 /\ (x:real) = (i:num->real) (n:num)} [6] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "{x:real | ?n. n < 0 /\\ (x = i n)} = {}")
  (fun th -> REWRITE_TAC [th; FINITE_RULES])),5;
      !(N:num).
          (FINITE:(real->bool)->bool)
          {(x:real) | ?(n:num).
                          (n:num) < (N:num) /\
                          (x:real) = (i:num->real) (n:num)}
          ==> (FINITE:(real->bool)->bool)
              {(x:real) | ?(n:num).
                              (n:num) < (SUC:num->num) (N:num) /\
                              (x:real) = (i:num->real) (n:num)} [7]
      proof
        let N be num;
        assume (FINITE:(real->bool)->bool)
               {(x:real) | ?(n:num).
                               (n:num) < (N:num) /\
                               (x:real) = (i:num->real) (n:num)} [8];
        !(x:real).
            (?(n:num).
                 ((n:num) = (N:num) \/ (n:num) < (N:num)) /\
                 (x:real) = (i:num->real) (n:num)) =
            ((x:real) = (i:num->real) (N:num) \/
             (?(n:num).
                  (n:num) < (N:num) /\ (x:real) = (i:num->real) (n:num))) [9]
          by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),8;
        {(x:real) | ?(n:num).
                        (n:num) < (SUC:num->num) (N:num) /\
                        (x:real) = (i:num->real) (n:num)} =
        (i:num->real) (N:num) INSERT
        {(x:real) | ?(n:num).
                        (n:num) < (N:num) /\
                        (x:real) = (i:num->real) (n:num)} [10]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT; LT]),8,9;
        (FINITE:(real->bool)->bool)
        {(x:real) | ?(n:num).
                        (n:num) < (N:num) /\
                        (x:real) = (i:num->real) (n:num)} [11]
          by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),8;
        (FINITE:(real->bool)->bool)
        ((i:num->real) (N:num) INSERT
         {(x:real) | ?(n:num).
                         (n:num) < (N:num) /\
                         (x:real) = (i:num->real) (n:num)}) [12]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (CONJUNCT2 FINITE_RULES)),8,11;
      qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "{x:real | ?n. n < SUC N /\\ (x = i n)} =\n                    (i N) INSERT {x:real | ?n. n < N /\\ (x = i n)}")
  SUBST1_TAC),8,10,12;
      !(N:num).
          (FINITE:(real->bool)->bool)
          {(x:real) | ?(n:num).
                          (n:num) < (N:num) /\
                          (x:real) = (i:num->real) (n:num)} [13]
        by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),6,7;
      (FINITE:(real->bool)->bool)
      {(x:real) | ?(n:num).
                      (n:num) < (N:num) /\
                      (x:real) = (i:num->real) (n:num)} [14]
        by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "N:num"), (parse_term "N:num"))),4,13;
      {(x:real) | (poly:(real)list->real->real) (p:(real)list) (x:real) =
                  (real_of_num:num->real)0} SUBSET
      {(x:real) | ?(n:num).
                      (n:num) < (N:num) /\
                      (x:real) = (i:num->real) (n:num)} [15]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [SUBSET; IN_ELIM_THM]),4;
      ((((/\) :bool->bool->bool)
        ((FINITE :(real->bool)->bool)
         ((GSPEC :(real->bool)->real->bool)
          (\(v :real).
           (((?) :(real->bool)->bool)
            (\(x :real).
             ((((SETSPEC :real->bool->real->bool) (v :real))
               (((?) :(num->bool)->bool)
                (\(n :num).
                 ((((/\) :bool->bool->bool)
                   ((((<) :num->num->bool) (n :num)) (N :num)))
                  ((((=) :real->real->bool) (x :real))
                   ((i :num->real) (n :num))))))) (x :real))))))))
       ((((SUBSET) :(real->bool)->(real->bool)->bool)
         ((GSPEC :(real->bool)->real->bool)
          (\(v :real).
           (((?) :(real->bool)->bool)
            (\(x :real).
             ((((SETSPEC :real->bool->real->bool) (v :real))
               ((((=) :real->real->bool)
                 (((poly :(real)list->real->real) (p :(real)list))
                  (x :real)))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) (_0 :num))))) (x :real)))))))
        ((GSPEC :(real->bool)->real->bool)
         (\(v :real).
          (((?) :(real->bool)->bool)
           (\(x :real).
            ((((SETSPEC :real->bool->real->bool) (v :real))
              (((?) :(num->bool)->bool)
               (\(n :num).
                ((((/\) :bool->bool->bool)
                  ((((<) :num->num->bool) (n :num)) (N :num)))
                 ((((=) :real->real->bool) (x :real))
                  ((i :num->real) (n :num))))))) (x :real)))))))) [16]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,14,15;
      ?(t:real->bool).
          (FINITE:(real->bool)->bool) (t:real->bool) /\
          {(x:real) | (poly:(real)list->real->real) (p:(real)list)
                      (x:real) =
                      (real_of_num:num->real)0} SUBSET
          (t:real->bool) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "{x:real | ?n:num. n < N /\\ (x = i n)}")),4,16;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_SUBSET),4,17;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "i:num->real") ASSUME_TAC)),3;
  (?(N:num) (i:num->real).
       !(x:real).
           (poly:(real)list->real->real) (p:(real)list) (x:real) =
           (real_of_num:num->real)0
           ==> (?(n:num).
                    (n:num) < (N:num) /\
                    (x:real) = (i:num->real) (n:num)))
  ==> (FINITE:(real->bool)->bool)
      {(x:real) | (poly:(real)list->real->real) (p:(real)list) (x:real) =
                  (real_of_num:num->real)0} [18]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "N:num") MP_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [POLY_ROOTS_FINITE]),18;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Crude bound for polynomial.                                               *)
(* ------------------------------------------------------------------------- *)

let POLY_MONO = Miz3_inline.prove
 (`!x k p. abs(x) <= k ==> abs(poly p x) <= poly (MAP abs p) k`,
  ("@binding:Library/poly.ml:1209:4:POLY_MONO:0", {miz|!(x:real) (k:real) (p:(real)list).
    (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    (k:real)
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((poly:(real)list->real->real) (p:(real)list) (x:real)))
        ((poly:(real)list->real->real)
         ((MAP:(real->real)->(real)list->(real)list)
          (real_abs:real->real)
         (p:(real)list))
        (k:real)) [1]
proof
  let x be real;
  !(k:real) (p:(real)list).
      (real_le:real->real->bool) ((real_abs:real->real) (x:real))
      (k:real)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((poly:(real)list->real->real) (p:(real)list) (x:real)))
          ((poly:(real)list->real->real)
           ((MAP:(real->real)->(real)list->(real)list)
            (real_abs:real->real)
           (p:(real)list))
          (k:real)) [2]
  proof
    let k be real;
    (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    (k:real)
    ==> (!(p:(real)list).
             (real_le:real->real->bool)
             ((real_abs:real->real)
             ((poly:(real)list->real->real) (p:(real)list) (x:real)))
             ((poly:(real)list->real->real)
              ((MAP:(real->real)->(real)list->(real)list)
               (real_abs:real->real)
              (p:(real)list))
             (k:real))) [3]
    proof
      assume (real_le:real->real->bool)
             ((real_abs:real->real) (x:real))
             (k:real) [4];
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((poly:(real)list->real->real) [] (x:real)))
      ((poly:(real)list->real->real)
       ((MAP:(real->real)->(real)list->(real)list)
        (real_abs:real->real)
       [])
      (k:real)) [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [poly; REAL_LE_REFL; MAP; REAL_ABS_0]),4;
      !(h:real) (t:(real)list).
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((poly:(real)list->real->real) (t:(real)list) (x:real)))
          ((poly:(real)list->real->real)
           ((MAP:(real->real)->(real)list->(real)list)
            (real_abs:real->real)
           (t:(real)list))
          (k:real))
          ==> (real_le:real->real->bool)
              ((real_abs:real->real)
              ((poly:(real)list->real->real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))
              (x:real)))
              ((poly:(real)list->real->real)
               ((MAP:(real->real)->(real)list->(real)list)
                (real_abs:real->real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))
              (k:real)) [6]
      proof
        let h be real;
        let t be (real)list;
        assume (real_le:real->real->bool)
               ((real_abs:real->real)
               ((poly:(real)list->real->real) (t:(real)list) (x:real)))
               ((poly:(real)list->real->real)
                ((MAP:(real->real)->(real)list->(real)list)
                 (real_abs:real->real)
                (t:(real)list))
               (k:real)) [7];
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_abs:real->real) (x:real)) /\
        (real_le:real->real->bool) ((real_abs:real->real) (x:real))
        (k:real) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_abs:real->real)
        ((poly:(real)list->real->real) (t:(real)list) (x:real))) /\
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((poly:(real)list->real->real) (t:(real)list) (x:real)))
        ((poly:(real)list->real->real)
         ((MAP:(real->real)->(real)list->(real)list)
          (real_abs:real->real)
         (t:(real)list))
        (k:real)) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_ABS_POS]),4,7;
        (real_le:real->real->bool)
        ((real_mul:real->real->real) ((real_abs:real->real) (x:real))
        ((real_abs:real->real)
        ((poly:(real)list->real->real) (t:(real)list) (x:real))))
        ((real_mul:real->real->real) (k:real)
        ((poly:(real)list->real->real)
         ((MAP:(real->real)->(real)list->(real)list)
          (real_abs:real->real)
         (t:(real)list))
        (k:real))) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),4,7,8;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real) (t:(real)list) (x:real))))
        ((real_mul:real->real->real) (k:real)
        ((poly:(real)list->real->real)
         ((MAP:(real->real)->(real)list->(real)list)
          (real_abs:real->real)
         (t:(real)list))
        (k:real))) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL]),4,7,9;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_add:real->real->real) (h:real)
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real) (t:(real)list) (x:real)))))
        ((real_add:real->real->real) ((real_abs:real->real) (h:real))
        ((real_abs:real->real)
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real) (t:(real)list) (x:real))))) /\
        (real_le:real->real->bool)
        ((real_add:real->real->real) ((real_abs:real->real) (h:real))
        ((real_abs:real->real)
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real) (t:(real)list) (x:real)))))
        ((real_add:real->real->real) ((real_abs:real->real) (h:real))
        ((real_mul:real->real->real) (k:real)
        ((poly:(real)list->real->real)
         ((MAP:(real->real)->(real)list->(real)list)
          (real_abs:real->real)
         (t:(real)list))
        (k:real)))) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ABS_TRIANGLE; REAL_LE_LADD]),4,7,10;
        ?(y:real).
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_add:real->real->real) (h:real)
            ((real_mul:real->real->real) (x:real)
            ((poly:(real)list->real->real) (t:(real)list) (x:real)))))
            (y:real) /\
            (real_le:real->real->bool) (y:real)
            ((real_add:real->real->real)
             ((real_abs:real->real) (h:real))
            ((real_mul:real->real->real) (k:real)
            ((poly:(real)list->real->real)
             ((MAP:(real->real)->(real)list->(real)list)
              (real_abs:real->real)
             (t:(real)list))
            (k:real)))) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "abs(h) + abs(x * poly t x)")),4,7,11;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_add:real->real->real) (h:real)
        ((real_mul:real->real->real) (x:real)
        ((poly:(real)list->real->real) (t:(real)list) (x:real)))))
        ((real_add:real->real->real) ((real_abs:real->real) (h:real))
        ((real_mul:real->real->real) (k:real)
        ((poly:(real)list->real->real)
         ((MAP:(real->real)->(real)list->(real)list)
          (real_abs:real->real)
         (t:(real)list))
        (k:real)))) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),4,7,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [poly; REAL_LE_REFL; MAP; REAL_ABS_0]),4,7,13;
    qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Conversions to perform operations if coefficients are rational constants. *)
(* ------------------------------------------------------------------------- *)

let POLY_DIFF_CONV =
  let aux_conv0 = GEN_REWRITE_CONV I [CONJUNCT1 poly_diff_aux]
  and aux_conv1 = GEN_REWRITE_CONV I [CONJUNCT2 poly_diff_aux]
  and diff_conv0 = GEN_REWRITE_CONV I (butlast (CONJUNCTS POLY_DIFF_CLAUSES))
  and diff_conv1 = GEN_REWRITE_CONV I [last (CONJUNCTS POLY_DIFF_CLAUSES)] in
  let rec POLY_DIFF_AUX_CONV tm =
   (aux_conv0 ORELSEC
    (aux_conv1 THENC
     LAND_CONV REAL_RAT_MUL_CONV THENC
     RAND_CONV (LAND_CONV NUM_SUC_CONV THENC POLY_DIFF_AUX_CONV))) tm in
  diff_conv0 ORELSEC
  (diff_conv1 THENC POLY_DIFF_AUX_CONV);;

let POLY_CMUL_CONV =
  let cmul_conv0 = GEN_REWRITE_CONV I [CONJUNCT1 poly_cmul]
  and cmul_conv1 = GEN_REWRITE_CONV I [CONJUNCT2 poly_cmul] in
  let rec POLY_CMUL_CONV tm =
   (cmul_conv0 ORELSEC
    (cmul_conv1 THENC
     LAND_CONV REAL_RAT_MUL_CONV THENC
     RAND_CONV POLY_CMUL_CONV)) tm in
  POLY_CMUL_CONV;;

let POLY_ADD_CONV =
  let add_conv0 = GEN_REWRITE_CONV I (butlast (CONJUNCTS POLY_ADD_CLAUSES))
  and add_conv1 = GEN_REWRITE_CONV I [last (CONJUNCTS POLY_ADD_CLAUSES)] in
  let rec POLY_ADD_CONV tm =
   (add_conv0 ORELSEC
    (add_conv1 THENC
     LAND_CONV REAL_RAT_ADD_CONV THENC
     RAND_CONV POLY_ADD_CONV)) tm in
  POLY_ADD_CONV;;

let POLY_MUL_CONV =
  let mul_conv0 = GEN_REWRITE_CONV I [CONJUNCT1 POLY_MUL_CLAUSES]
  and mul_conv1 = GEN_REWRITE_CONV I [CONJUNCT1(CONJUNCT2 POLY_MUL_CLAUSES)]
  and mul_conv2 = GEN_REWRITE_CONV I [CONJUNCT2(CONJUNCT2 POLY_MUL_CLAUSES)] in
  let rec POLY_MUL_CONV tm =
   (mul_conv0 ORELSEC
    (mul_conv1 THENC POLY_CMUL_CONV) ORELSEC
    (mul_conv2 THENC
     LAND_CONV POLY_CMUL_CONV THENC
     RAND_CONV(RAND_CONV POLY_MUL_CONV) THENC
     POLY_ADD_CONV)) tm in
  POLY_MUL_CONV;;

let POLY_NORMALIZE_CONV =
  let pth = Miz3_inline.prove
   (`normalize (CONS h t) =
      (\n. if n = [] then if h = &0 then [] else [h] else CONS h n)
      (normalize t)`,
    ("@binding:Library/poly.ml:1271:12:__miz3_local_57543:0", {miz|parameter h be real;
parameter t be (real)list;
(normalize:(real)list->(real)list)
((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
(\(n:(real)list).
     if (n:(real)list) = []
     then if (h:real) = (real_of_num:num->real)0
          then []
          else [(h:real)]
     else (CONS:real->(real)list->(real)list) (h:real) (n:(real)list))
((normalize:(real)list->(real)list) (t:(real)list)) [1] by MIZ3_HOL_RAW (fun () -> (fun _ -> (REWRITE_TAC [normalize])));
|miz})) in
  let norm_conv0 = GEN_REWRITE_CONV I [CONJUNCT1 normalize]
  and norm_conv1 = GEN_REWRITE_CONV I [pth]
  and norm_conv2 = GEN_REWRITE_CONV DEPTH_CONV
   [COND_CLAUSES; NOT_CONS_NIL; EQT_INTRO(SPEC_ALL EQ_REFL)] in
  let rec POLY_NORMALIZE_CONV tm =
   (norm_conv0 ORELSEC
    (norm_conv1 THENC
     RAND_CONV POLY_NORMALIZE_CONV THENC
     BETA_CONV THENC
     RATOR_CONV(RAND_CONV(RATOR_CONV(LAND_CONV REAL_RAT_EQ_CONV))) THENC
     norm_conv2)) tm in
  POLY_NORMALIZE_CONV;;

(* ------------------------------------------------------------------------- *)
(* Some theorems asserting that operations give non-nil results.             *)
(* ------------------------------------------------------------------------- *)

let NOT_POLY_CMUL_NIL = Miz3_inline.prove
 (`!h p. ~(p = []) ==> ~((h ## p) = [])`,
  ("@binding:Library/poly.ml:1293:4:NOT_POLY_CMUL_NIL:0", {miz|!(h:real) (p:(real)list).
    ~((p:(real)list) = [])
    ==> ~((poly_cmul:real->(real)list->(real)list) (h:real)
          (p:(real)list) =
          []) [1]
proof
  let h be real;
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
      (NIL :(real)list))))
   (((~) :bool->bool)
    ((((=) :(real)list->(real)list->bool)
      (((poly_cmul :real->(real)list->(real)list) (h :real))
       (NIL :(real)list))) (NIL :(real)list)))) [2] by SIMP_TAC [];
  !(h':real) (t:(real)list).
      (~((t:(real)list) = [])
       ==> ~((poly_cmul:real->(real)list->(real)list) (h:real)
             (t:(real)list) =
             []))
      ==> ~((CONS:real->(real)list->(real)list) (h':real)
            (t:(real)list) =
            [])
      ==> ~((poly_cmul:real->(real)list->(real)list) (h:real)
            ((CONS:real->(real)list->(real)list) (h':real)
            (t:(real)list)) =
            []) [3]
  proof
    let h' be real;
    let t be (real)list;
    assume ~((t:(real)list) = [])
           ==> ~((poly_cmul:real->(real)list->(real)list) (h:real)
                 (t:(real)list) =
                 []) [4];
  qed by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [poly_cmul; NOT_CONS_NIL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let NOT_POLY_MUL_NIL = Miz3_inline.prove
 (`!p1 p2. ~(p1 = []) /\ ~(p2 = []) ==> ~((p1 ** p2) = [])`,
  ("@binding:Library/poly.ml:1298:4:NOT_POLY_MUL_NIL:0", {miz|!(p1:(real)list) (p2:(real)list).
    ~((p1:(real)list) = []) /\ ~((p2:(real)list) = [])
    ==> ~((poly_mul:(real)list->(real)list->(real)list) (p1:(real)list)
          (p2:(real)list) =
          []) [1]
proof
  (((!) :((real)list->bool)->bool)
   (\(p2 :(real)list).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
          (NIL :(real)list))))
       (((~) :bool->bool)
        ((((=) :(real)list->(real)list->bool) (p2 :(real)list))
         (NIL :(real)list)))))
     (((~) :bool->bool)
      ((((=) :(real)list->(real)list->bool)
        (((poly_mul :(real)list->(real)list->(real)list)
          (NIL :(real)list)) (p2 :(real)list))) (NIL :(real)list)))))) [2]
    by SIMP_TAC [];
  !(h:real) (t:(real)list).
      (!(p2:(real)list).
           ~((t:(real)list) = []) /\ ~((p2:(real)list) = [])
           ==> ~((poly_mul:(real)list->(real)list->(real)list)
                 (t:(real)list)
                 (p2:(real)list) =
                 []))
      ==> (!(p2:(real)list).
               ~((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list) =
                 []) /\
               ~((p2:(real)list) = [])
               ==> ~((poly_mul:(real)list->(real)list->(real)list)
                     ((CONS:real->(real)list->(real)list) (h:real)
                     (t:(real)list))
                     (p2:(real)list) =
                     [])) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(p2:(real)list).
               ~((t:(real)list) = []) /\ ~((p2:(real)list) = [])
               ==> ~((poly_mul:(real)list->(real)list->(real)list)
                     (t:(real)list)
                     (p2:(real)list) =
                     []) [4];
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :(real)list->(real)list->bool)
           (((CONS :real->(real)list->(real)list) (h :real))
            (t :(real)list))) (NIL :(real)list))))
       (((~) :bool->bool)
        ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
         (NIL :(real)list)))))
     (((~) :bool->bool)
      ((((=) :(real)list->(real)list->bool)
        (((poly_mul :(real)list->(real)list->(real)list)
          (((CONS :real->(real)list->(real)list) (h :real))
           (t :(real)list))) (NIL :(real)list))) (NIL :(real)list)))) [5]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC []),4;
    !(h':real) (t':(real)list).
        (~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
           []) /\
         ~((t':(real)list) = [])
         ==> ~((poly_mul:(real)list->(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))
               (t':(real)list) =
               []))
        ==> ~((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list) =
              []) /\
            ~((CONS:real->(real)list->(real)list) (h':real)
              (t':(real)list) =
              [])
        ==> ~((poly_mul:(real)list->(real)list->(real)list)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list))
              ((CONS:real->(real)list->(real)list) (h':real)
              (t':(real)list)) =
              []) [6]
    proof
      let h' be real;
      let t' be (real)list;
      assume ~((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list) =
               []) /\
             ~((t':(real)list) = [])
             ==> ~((poly_mul:(real)list->(real)list->(real)list)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list))
                   (t':(real)list) =
                   []) [7];
      (((~) :bool->bool)
       ((((=) :(real)list->(real)list->bool)
         ((((COND :bool->(real)list->(real)list->(real)list)
            ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
             (NIL :(real)list)))
           (((poly_cmul :real->(real)list->(real)list) (h :real))
            (((CONS :real->(real)list->(real)list) (h' :real))
             (t' :(real)list))))
          (((poly_add :(real)list->(real)list->(real)list)
            (((poly_cmul :real->(real)list->(real)list) (h :real))
             (((CONS :real->(real)list->(real)list) (h' :real))
              (t' :(real)list))))
           (((CONS :real->(real)list->(real)list)
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
            (((poly_mul :(real)list->(real)list->(real)list)
              (NIL :(real)list))
             (((CONS :real->(real)list->(real)list) (h' :real))
              (t' :(real)list))))))) (NIL :(real)list))) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [poly_cmul; NOT_CONS_NIL]),4,7;
      !(h'':real) (t'':(real)list).
          ~((if (t'':(real)list) = []
             then (poly_cmul:real->(real)list->(real)list) (h:real)
                  ((CONS:real->(real)list->(real)list) (h':real)
                  (t':(real)list))
             else (poly_add:(real)list->(real)list->(real)list)
                  ((poly_cmul:real->(real)list->(real)list) (h:real)
                  ((CONS:real->(real)list->(real)list) (h':real)
                  (t':(real)list)))
                  ((CONS:real->(real)list->(real)list)
                   ((real_of_num:num->real)0)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   (t'':(real)list)
                  ((CONS:real->(real)list->(real)list) (h':real)
                  (t':(real)list))))) =
            [])
          ==> ~((if (CONS:real->(real)list->(real)list) (h'':real)
                    (t'':(real)list) =
                    []
                 then (poly_cmul:real->(real)list->(real)list) (h:real)
                      ((CONS:real->(real)list->(real)list) (h':real)
                      (t':(real)list))
                 else (poly_add:(real)list->(real)list->(real)list)
                      ((poly_cmul:real->(real)list->(real)list)
                       (h:real)
                      ((CONS:real->(real)list->(real)list) (h':real)
                      (t':(real)list)))
                      ((CONS:real->(real)list->(real)list)
                       ((real_of_num:num->real)0)
                      ((poly_mul:(real)list->(real)list->(real)list)
                       ((CONS:real->(real)list->(real)list) (h'':real)
                       (t'':(real)list))
                      ((CONS:real->(real)list->(real)list) (h':real)
                      (t':(real)list))))) =
                []) [9]
      proof
        let h'' be real;
        let t'' be (real)list;
        assume ~((if (t'':(real)list) = []
                  then (poly_cmul:real->(real)list->(real)list)
                       (h:real)
                       ((CONS:real->(real)list->(real)list) (h':real)
                       (t':(real)list))
                  else (poly_add:(real)list->(real)list->(real)list)
                       ((poly_cmul:real->(real)list->(real)list)
                        (h:real)
                       ((CONS:real->(real)list->(real)list) (h':real)
                       (t':(real)list)))
                       ((CONS:real->(real)list->(real)list)
                        ((real_of_num:num->real)0)
                       ((poly_mul:(real)list->(real)list->(real)list)
                        (t'':(real)list)
                       ((CONS:real->(real)list->(real)list) (h':real)
                       (t':(real)list))))) =
                 []) [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC [poly_cmul; poly_add; NOT_CONS_NIL]),4,7,10;
      !(t:(real)list).
          ~((if (t:(real)list) = []
             then (poly_cmul:real->(real)list->(real)list) (h:real)
                  ((CONS:real->(real)list->(real)list) (h':real)
                  (t':(real)list))
             else (poly_add:(real)list->(real)list->(real)list)
                  ((poly_cmul:real->(real)list->(real)list) (h:real)
                  ((CONS:real->(real)list->(real)list) (h':real)
                  (t':(real)list)))
                  ((CONS:real->(real)list->(real)list)
                   ((real_of_num:num->real)0)
                  ((poly_mul:(real)list->(real)list->(real)list)
                   (t:(real)list)
                  ((CONS:real->(real)list->(real)list) (h':real)
                  (t':(real)list))))) =
            []) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),4,7,8,9;
      ~((if (t:(real)list) = []
         then (poly_cmul:real->(real)list->(real)list) (h:real)
              ((CONS:real->(real)list->(real)list) (h':real)
              (t':(real)list))
         else (poly_add:(real)list->(real)list->(real)list)
              ((poly_cmul:real->(real)list->(real)list) (h:real)
              ((CONS:real->(real)list->(real)list) (h':real)
              (t':(real)list)))
              ((CONS:real->(real)list->(real)list)
               ((real_of_num:num->real)0)
              ((poly_mul:(real)list->(real)list->(real)list)
               (t:(real)list)
              ((CONS:real->(real)list->(real)list) (h':real)
              (t':(real)list))))) =
        []) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "t:(real)list"), (parse_term "t:(real)list"))),4,7,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [poly_mul; NOT_CONS_NIL]),4,7,12;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let NOT_POLY_EXP_NIL =  Miz3_inline.prove
 (`!n p . ~(p = []) ==> ~((poly_exp p n) = [])`,
  ("@binding:Library/poly.ml:1311:4:NOT_POLY_EXP_NIL:0", {miz|!(n:num) (p:(real)list).
    ~((p:(real)list) = [])
    ==> ~((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num) =
          []) [1]
proof
  !(p:(real)list).
      ~((p:(real)list) = [])
      ==> ~((poly_exp:(real)list->num->(real)list) (p:(real)list) 0 =
            []) [2] by SIMP_TAC [poly_exp; NOT_CONS_NIL];
  !(n:num).
      (!(p:(real)list).
           ~((p:(real)list) = [])
           ==> ~((poly_exp:(real)list->num->(real)list) (p:(real)list)
                 (n:num) =
                 []))
      ==> (!(p:(real)list).
               ~((p:(real)list) = [])
               ==> ~((poly_exp:(real)list->num->(real)list)
                     (p:(real)list)
                     ((SUC:num->num) (n:num)) =
                     [])) [3]
  proof
    let n be num;
    assume !(p:(real)list).
               ~((p:(real)list) = [])
               ==> ~((poly_exp:(real)list->num->(real)list)
                     (p:(real)list)
                     (n:num) =
                     []) [4];
    ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
      (NIL :(real)list))))
    (((~) :bool->bool)
    ((((=) :(real)list->(real)list->bool)
      (((poly_exp :(real)list->num->(real)list) (NIL :(real)list))
       ((SUC :num->num) (n :num)))) (NIL :(real)list)))) [5]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC []),4;
    !(h:real) (t:(real)list).
        (~((t:(real)list) = [])
         ==> ~((poly_exp:(real)list->num->(real)list) (t:(real)list)
               ((SUC:num->num) (n:num)) =
               []))
        ==> ~((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list) =
              [])
        ==> ~((poly_exp:(real)list->num->(real)list)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list))
              ((SUC:num->num) (n:num)) =
              []) [6]
    proof
      let h be real;
      let t be (real)list;
      assume ~((t:(real)list) = [])
             ==> ~((poly_exp:(real)list->num->(real)list)
                   (t:(real)list)
                   ((SUC:num->num) (n:num)) =
                   []) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (exec_tactic "let lem001 = ASSUME (parse_term \"!p . ~(p = []) ==> ~(poly_exp p n = [])\") in\nlet lem002 =\n  SIMP_RULE [NOT_CONS_NIL] (SPEC (parse_term \"CONS (h:real) t\") lem001) in\nSIMP_TAC [lem002; NOT_POLY_MUL_NIL; poly_exp; NOT_CONS_NIL]"),4,7;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let NOT_POLY_EXP_X_NIL = Miz3_inline.prove
 (`!n. ~((poly_exp [&0;&1] n) = [])`,
  ("@binding:Library/poly.ml:1323:4:NOT_POLY_EXP_X_NIL:0", {miz|!(n:num).
    ~((poly_exp:(real)list->num->(real)list)
      [(real_of_num:num->real)0; (real_of_num:num->real)1]
      (n:num) =
      []) [1]
proof
  ~((poly_exp:(real)list->num->(real)list)
    [(real_of_num:num->real)0; (real_of_num:num->real)1]
    0 =
    []) [2] by SIMP_TAC [poly_exp; NOT_CONS_NIL];
  !(n:num).
      ~((poly_exp:(real)list->num->(real)list)
        [(real_of_num:num->real)0; (real_of_num:num->real)1]
        (n:num) =
        [])
      ==> ~((poly_exp:(real)list->num->(real)list)
            [(real_of_num:num->real)0; (real_of_num:num->real)1]
            ((SUC:num->num) (n:num)) =
            []) [3]
  proof
    let n be num;
    assume ~((poly_exp:(real)list->num->(real)list)
             [(real_of_num:num->real)0; (real_of_num:num->real)1]
             (n:num) =
             []) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (exec_tactic "let lem01 = prove ((parse_term \"~([&0;&1] = [])\"), (SIMP_TAC [NOT_CONS_NIL])) in\nASM_SIMP_TAC [poly_exp; NOT_POLY_MUL_NIL; lem01]"),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some general lemmas.                                                      *)
(* ------------------------------------------------------------------------- *)

let POLY_CMUL_LID = Miz3_inline.prove
 (`!p. &1 ## p = p`,
  ("@binding:Library/poly.ml:1334:4:POLY_CMUL_LID:0", {miz|!(p:(real)list).
    (poly_cmul:real->(real)list->(real)list) ((real_of_num:num->real)1)
    (p:(real)list) =
    (p:(real)list) [1]
proof
  (poly_cmul:real->(real)list->(real)list) ((real_of_num:num->real)1)
  [] =
  [] [2] by SIMP_TAC [poly_cmul];
  !(h:real) (t:(real)list).
      (poly_cmul:real->(real)list->(real)list)
      ((real_of_num:num->real)1)
      (t:(real)list) =
      (t:(real)list)
      ==> (poly_cmul:real->(real)list->(real)list)
          ((real_of_num:num->real)1)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
          (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [3]
  proof
    let h be real;
    let t be (real)list;
    assume (poly_cmul:real->(real)list->(real)list)
           ((real_of_num:num->real)1)
           (t:(real)list) =
           (t:(real)list) [4];
    (CONS:real->(real)list->(real)list)
    ((real_mul:real->real->real) ((real_of_num:num->real)1) (h:real))
    (t:(real)list) =
    (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [5]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [REAL_ARITH (parse_term "&1 * h = h")]),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [poly_cmul]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let POLY_MUL_LID = Miz3_inline.prove
 (`!p. [&1] ** p = p`,
  ("@binding:Library/poly.ml:1340:4:POLY_MUL_LID:0", {miz|!(p:(real)list).
    (poly_mul:(real)list->(real)list->(real)list)
    [(real_of_num:num->real)1]
    (p:(real)list) =
    (p:(real)list) [1]
proof
  (poly_mul:(real)list->(real)list->(real)list)
  [(real_of_num:num->real)1]
  [] =
  [] [2] by SIMP_TAC [poly_mul; poly_cmul];
  !(h:real) (t:(real)list).
      (poly_mul:(real)list->(real)list->(real)list)
      [(real_of_num:num->real)1]
      (t:(real)list) =
      (t:(real)list)
      ==> (poly_mul:(real)list->(real)list->(real)list)
          [(real_of_num:num->real)1]
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
          (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [3]
  proof
    let h be real;
    let t be (real)list;
    assume (poly_mul:(real)list->(real)list->(real)list)
           [(real_of_num:num->real)1]
           (t:(real)list) =
           (t:(real)list) [4];
    ((((=) :(real)list->(real)list->bool)
    ((((COND :bool->(real)list->(real)list->(real)list)
       ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
        (NIL :(real)list)))
      (((poly_cmul :real->(real)list->(real)list)
        ((real_of_num :num->real)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       (((CONS :real->(real)list->(real)list) (h :real))
        (t :(real)list))))
     (((poly_add :(real)list->(real)list->(real)list)
       (((poly_cmul :real->(real)list->(real)list)
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        (((CONS :real->(real)list->(real)list) (h :real))
         (t :(real)list))))
      (((CONS :real->(real)list->(real)list)
        ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
       (((poly_mul :(real)list->(real)list->(real)list)
         (NIL :(real)list))
        (((CONS :real->(real)list->(real)list) (h :real))
         (t :(real)list)))))))
    (((CONS :real->(real)list->(real)list) (h :real)) (t :(real)list))) [5]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [POLY_CMUL_LID]),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [poly_mul]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let POLY_MUL_RID = Miz3_inline.prove
 (`!p. p ** [&1] = p`,
  ("@binding:Library/poly.ml:1346:4:POLY_MUL_RID:0", {miz|!(p:(real)list).
    (poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
    [(real_of_num:num->real)1] =
    (p:(real)list) [1]
proof
  (poly_mul:(real)list->(real)list->(real)list) []
  [(real_of_num:num->real)1] =
  [] [2] by SIMP_TAC [poly_mul];
  !(h:real) (t:(real)list).
      (poly_mul:(real)list->(real)list->(real)list) (t:(real)list)
      [(real_of_num:num->real)1] =
      (t:(real)list)
      ==> (poly_mul:(real)list->(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
          [(real_of_num:num->real)1] =
          (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [3]
  proof
    let h be real;
    let t be (real)list;
    assume (poly_mul:(real)list->(real)list->(real)list) (t:(real)list)
           [(real_of_num:num->real)1] =
           (t:(real)list) [4];
    (t:(real)list) = []
    ==> (poly_mul:(real)list->(real)list->(real)list)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        [(real_of_num:num->real)1] =
        (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [5]
    proof
      assume (t:(real)list) = [] [6];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [poly_mul;
  poly_cmul;
  poly_add;
  NOT_CONS_NIL;
  HD;
  TL;
  REAL_ARITH (parse_term "h + (real_of_num 0) = h");
  REAL_ARITH (parse_term "h * (real_of_num 1) = h")]),4,6;
    ~((t:(real)list) = [])
    ==> (poly_mul:(real)list->(real)list->(real)list)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        [(real_of_num:num->real)1] =
        (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [7]
    proof
      assume ~((t:(real)list) = []) [8];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [poly_mul;
  poly_cmul;
  poly_add;
  NOT_CONS_NIL;
  HD;
  TL;
  REAL_ARITH (parse_term "h + (real_of_num 0) = h");
  REAL_ARITH (parse_term "h * (real_of_num 1) = h")]),4,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "t:(real)list = []")),4,5,7;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let POLY_ADD_SYM = Miz3_inline.prove
 (`!x y . x ++ y = y ++ x`,
  ("@binding:Library/poly.ml:1355:4:POLY_ADD_SYM:0", {miz|!(x:(real)list) (y:(real)list).
    (poly_add:(real)list->(real)list->(real)list) (x:(real)list)
    (y:(real)list) =
    (poly_add:(real)list->(real)list->(real)list) (y:(real)list)
    (x:(real)list) [1]
proof
  (poly_add:(real)list->(real)list->(real)list) [] [] =
  (poly_add:(real)list->(real)list->(real)list) [] [] [2]
    by SIMP_TAC [poly_add];
  !(h:real) (t:(real)list).
      (poly_add:(real)list->(real)list->(real)list) [] (t:(real)list) =
      (poly_add:(real)list->(real)list->(real)list) (t:(real)list) []
      ==> (poly_add:(real)list->(real)list->(real)list) []
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
          (poly_add:(real)list->(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
          [] [3]
  proof
    let h be real;
    let t be (real)list;
    assume (poly_add:(real)list->(real)list->(real)list) []
           (t:(real)list) =
           (poly_add:(real)list->(real)list->(real)list) (t:(real)list)
           [] [4];
  qed by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [poly_add]),4;
  !(y:(real)list).
      (poly_add:(real)list->(real)list->(real)list) [] (y:(real)list) =
      (poly_add:(real)list->(real)list->(real)list) (y:(real)list) [] [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !(h:real) (t:(real)list).
      (!(y:(real)list).
           (poly_add:(real)list->(real)list->(real)list) (t:(real)list)
           (y:(real)list) =
           (poly_add:(real)list->(real)list->(real)list) (y:(real)list)
           (t:(real)list))
      ==> (!(y:(real)list).
               (poly_add:(real)list->(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))
               (y:(real)list) =
               (poly_add:(real)list->(real)list->(real)list)
               (y:(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))) [6]
  proof
    let h be real;
    let t be (real)list;
    assume !(y:(real)list).
               (poly_add:(real)list->(real)list->(real)list)
               (t:(real)list)
               (y:(real)list) =
               (poly_add:(real)list->(real)list->(real)list)
               (y:(real)list)
               (t:(real)list) [7];
    (poly_add:(real)list->(real)list->(real)list)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
    [] =
    (poly_add:(real)list->(real)list->(real)list) []
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) [8]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [poly_add]),7;
    !(h':real) (t':(real)list).
        (poly_add:(real)list->(real)list->(real)list)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        (t':(real)list) =
        (poly_add:(real)list->(real)list->(real)list) (t':(real)list)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        ==> (poly_add:(real)list->(real)list->(real)list)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list))
            ((CONS:real->(real)list->(real)list) (h':real)
            (t':(real)list)) =
            (poly_add:(real)list->(real)list->(real)list)
            ((CONS:real->(real)list->(real)list) (h':real)
            (t':(real)list))
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)) [9]
    proof
      let h' be real;
      let t' be (real)list;
      assume (poly_add:(real)list->(real)list->(real)list)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))
             (t':(real)list) =
             (poly_add:(real)list->(real)list->(real)list)
             (t':(real)list)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)) [10];
      (CONS:real->(real)list->(real)list)
      ((real_add:real->real->real) (h:real) (h':real))
      ((poly_add:(real)list->(real)list->(real)list) (t':(real)list)
      (t:(real)list)) =
      (CONS:real->(real)list->(real)list)
      ((real_add:real->real->real) (h':real) (h:real))
      ((poly_add:(real)list->(real)list->(real)list) (t':(real)list)
      (t:(real)list)) [11]
        by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [SPECL [parse_term "h:real"; parse_term "h':real"] REAL_ADD_SYM]),7,10;
      (CONS:real->(real)list->(real)list)
      ((real_add:real->real->real) (h:real) (h':real))
      ((poly_add:(real)list->(real)list->(real)list) (t:(real)list)
      (t':(real)list)) =
      (CONS:real->(real)list->(real)list)
      ((real_add:real->real->real) (h':real) (h:real))
      ((poly_add:(real)list->(real)list->(real)list) (t':(real)list)
      (t:(real)list)) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lem1 = ASSUME (parse_term \"!y . t ++ y = y ++ t\") in\nlet lem2 = SPEC (parse_term \"t':(real)list\") lem1 in ONCE_REWRITE_TAC [lem2]"),7,10,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [POLY_ADD_CLAUSES]),7,10,12;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
|miz}));;

let POLY_ADD_ASSOC = Miz3_inline.prove
 (`!x y z . x ++ (y ++ z) = (x ++ y) ++ z`,
  ("@binding:Library/poly.ml:1369:4:POLY_ADD_ASSOC:0", {miz|!(x:(real)list) (y:(real)list) (z:(real)list).
    (poly_add:(real)list->(real)list->(real)list) (x:(real)list)
    ((poly_add:(real)list->(real)list->(real)list) (y:(real)list)
    (z:(real)list)) =
    (poly_add:(real)list->(real)list->(real)list)
    ((poly_add:(real)list->(real)list->(real)list) (x:(real)list)
    (y:(real)list))
    (z:(real)list) [1]
proof
  !(y:(real)list) (z:(real)list).
      (poly_add:(real)list->(real)list->(real)list) []
      ((poly_add:(real)list->(real)list->(real)list) (y:(real)list)
      (z:(real)list)) =
      (poly_add:(real)list->(real)list->(real)list)
      ((poly_add:(real)list->(real)list->(real)list) [] (y:(real)list))
      (z:(real)list) [2] by SIMP_TAC [POLY_ADD_CLAUSES];
  !(h:real) (t:(real)list).
      (!(y:(real)list) (z:(real)list).
           (poly_add:(real)list->(real)list->(real)list) (t:(real)list)
           ((poly_add:(real)list->(real)list->(real)list)
            (y:(real)list)
           (z:(real)list)) =
           (poly_add:(real)list->(real)list->(real)list)
           ((poly_add:(real)list->(real)list->(real)list)
            (t:(real)list)
           (y:(real)list))
           (z:(real)list))
      ==> (!(y:(real)list) (z:(real)list).
               (poly_add:(real)list->(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))
               ((poly_add:(real)list->(real)list->(real)list)
                (y:(real)list)
               (z:(real)list)) =
               (poly_add:(real)list->(real)list->(real)list)
               ((poly_add:(real)list->(real)list->(real)list)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))
               (y:(real)list))
               (z:(real)list)) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(y:(real)list) (z:(real)list).
               (poly_add:(real)list->(real)list->(real)list)
               (t:(real)list)
               ((poly_add:(real)list->(real)list->(real)list)
                (y:(real)list)
               (z:(real)list)) =
               (poly_add:(real)list->(real)list->(real)list)
               ((poly_add:(real)list->(real)list->(real)list)
                (t:(real)list)
               (y:(real)list))
               (z:(real)list) [4];
    !(z:(real)list).
        (poly_add:(real)list->(real)list->(real)list)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        ((poly_add:(real)list->(real)list->(real)list) []
        (z:(real)list)) =
        (poly_add:(real)list->(real)list->(real)list)
        ((poly_add:(real)list->(real)list->(real)list)
         ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        [])
        (z:(real)list) [5]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [POLY_ADD_CLAUSES]),4;
    !(h':real) (t':(real)list).
        (!(z:(real)list).
             (poly_add:(real)list->(real)list->(real)list)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))
             ((poly_add:(real)list->(real)list->(real)list)
              (t':(real)list)
             (z:(real)list)) =
             (poly_add:(real)list->(real)list->(real)list)
             ((poly_add:(real)list->(real)list->(real)list)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list))
             (t':(real)list))
             (z:(real)list))
        ==> (!(z:(real)list).
                 (poly_add:(real)list->(real)list->(real)list)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list))
                 ((poly_add:(real)list->(real)list->(real)list)
                  ((CONS:real->(real)list->(real)list) (h':real)
                  (t':(real)list))
                 (z:(real)list)) =
                 (poly_add:(real)list->(real)list->(real)list)
                 ((poly_add:(real)list->(real)list->(real)list)
                  ((CONS:real->(real)list->(real)list) (h:real)
                  (t:(real)list))
                 ((CONS:real->(real)list->(real)list) (h':real)
                 (t':(real)list)))
                 (z:(real)list)) [6]
    proof
      let h' be real;
      let t' be (real)list;
      assume !(z:(real)list).
                 (poly_add:(real)list->(real)list->(real)list)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list))
                 ((poly_add:(real)list->(real)list->(real)list)
                  (t':(real)list)
                 (z:(real)list)) =
                 (poly_add:(real)list->(real)list->(real)list)
                 ((poly_add:(real)list->(real)list->(real)list)
                  ((CONS:real->(real)list->(real)list) (h:real)
                  (t:(real)list))
                 (t':(real)list))
                 (z:(real)list) [7];
      (poly_add:(real)list->(real)list->(real)list)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
      ((poly_add:(real)list->(real)list->(real)list)
       ((CONS:real->(real)list->(real)list) (h':real) (t':(real)list))
      []) =
      (poly_add:(real)list->(real)list->(real)list)
      ((poly_add:(real)list->(real)list->(real)list)
       ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
      ((CONS:real->(real)list->(real)list) (h':real) (t':(real)list)))
      [] [8]
        by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [POLY_ADD_CLAUSES]),4,7;
      !(h'':real) (t'':(real)list).
          (poly_add:(real)list->(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
          ((poly_add:(real)list->(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h':real)
           (t':(real)list))
          (t'':(real)list)) =
          (poly_add:(real)list->(real)list->(real)list)
          ((poly_add:(real)list->(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list))
          ((CONS:real->(real)list->(real)list) (h':real)
          (t':(real)list)))
          (t'':(real)list)
          ==> (poly_add:(real)list->(real)list->(real)list)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list))
              ((poly_add:(real)list->(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h':real)
               (t':(real)list))
              ((CONS:real->(real)list->(real)list) (h'':real)
              (t'':(real)list))) =
              (poly_add:(real)list->(real)list->(real)list)
              ((poly_add:(real)list->(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))
              ((CONS:real->(real)list->(real)list) (h':real)
              (t':(real)list)))
              ((CONS:real->(real)list->(real)list) (h'':real)
              (t'':(real)list)) [9]
      proof
        let h'' be real;
        let t'' be (real)list;
        assume (poly_add:(real)list->(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))
               ((poly_add:(real)list->(real)list->(real)list)
                ((CONS:real->(real)list->(real)list) (h':real)
                (t':(real)list))
               (t'':(real)list)) =
               (poly_add:(real)list->(real)list->(real)list)
               ((poly_add:(real)list->(real)list->(real)list)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))
               ((CONS:real->(real)list->(real)list) (h':real)
               (t':(real)list)))
               (t'':(real)list) [10];
        (CONS:real->(real)list->(real)list)
        ((real_add:real->real->real)
         ((real_add:real->real->real) (h:real) (h':real))
        (h'':real))
        ((poly_add:(real)list->(real)list->(real)list) (t:(real)list)
        ((poly_add:(real)list->(real)list->(real)list) (t':(real)list)
        (t'':(real)list))) =
        (CONS:real->(real)list->(real)list)
        ((real_add:real->real->real)
         ((real_add:real->real->real) (h:real) (h':real))
        (h'':real))
        ((poly_add:(real)list->(real)list->(real)list)
         ((poly_add:(real)list->(real)list->(real)list) (t:(real)list)
         (t':(real)list))
        (t'':(real)list)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (exec_tactic "let lem1 = ASSUME (parse_term \"!y z. t ++ y ++ z = (t ++ y) ++ z\") in\nlet lem2 =\n  SPECL [parse_term \"t':(real)list\"; parse_term \"t'':(real)list\"] lem1 in\nSIMP_TAC [lem2]"),4,7,10;
        (CONS:real->(real)list->(real)list)
        ((real_add:real->real->real) (h:real)
        ((real_add:real->real->real) (h':real) (h'':real)))
        ((poly_add:(real)list->(real)list->(real)list) (t:(real)list)
        ((poly_add:(real)list->(real)list->(real)list) (t':(real)list)
        (t'':(real)list))) =
        (CONS:real->(real)list->(real)list)
        ((real_add:real->real->real)
         ((real_add:real->real->real) (h:real) (h':real))
        (h'':real))
        ((poly_add:(real)list->(real)list->(real)list)
         ((poly_add:(real)list->(real)list->(real)list) (t:(real)list)
         (t':(real)list))
        (t'':(real)list)) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [REAL_ADD_ASSOC]),4,7,10,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [POLY_ADD_CLAUSES]),4,7,10,12;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),4,7,8,9;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Heads and tails resulting from operations.                                *)
(* ------------------------------------------------------------------------- *)

let TL_POLY_MUL_X = Miz3_inline.prove
 (`!p. TL ([&0;&1] ** p) = p`,
  ("@binding:Library/poly.ml:1390:4:TL_POLY_MUL_X:0", {miz|!(p:(real)list).
    (TL:(real)list->(real)list)
    ((poly_mul:(real)list->(real)list->(real)list)
     [(real_of_num:num->real)0; (real_of_num:num->real)1]
    (p:(real)list)) =
    (p:(real)list) [1]
proof
  (TL:(real)list->(real)list)
  (if [(real_of_num:num->real)1] = []
   then (poly_cmul:real->(real)list->(real)list)
        ((real_of_num:num->real)0)
        []
   else (poly_add:(real)list->(real)list->(real)list)
        ((poly_cmul:real->(real)list->(real)list)
         ((real_of_num:num->real)0)
        [])
        ((CONS:real->(real)list->(real)list) ((real_of_num:num->real)0)
        ((poly_mul:(real)list->(real)list->(real)list)
         [(real_of_num:num->real)1]
        []))) =
  [] [2] by SIMP_TAC [NOT_CONS_NIL; poly_cmul; poly_add; TL; poly_mul];
  (TL:(real)list->(real)list)
  ((poly_mul:(real)list->(real)list->(real)list)
   [(real_of_num:num->real)0; (real_of_num:num->real)1]
  []) =
  [] [3] by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [poly_mul]),2;
  !(h:real) (t:(real)list).
      (TL:(real)list->(real)list)
      ((poly_mul:(real)list->(real)list->(real)list)
       [(real_of_num:num->real)0; (real_of_num:num->real)1]
      (t:(real)list)) =
      (t:(real)list)
      ==> (TL:(real)list->(real)list)
          ((poly_mul:(real)list->(real)list->(real)list)
           [(real_of_num:num->real)0; (real_of_num:num->real)1]
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
          (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [4]
  proof
    let h be real;
    let t be (real)list;
    assume (TL:(real)list->(real)list)
           ((poly_mul:(real)list->(real)list->(real)list)
            [(real_of_num:num->real)0; (real_of_num:num->real)1]
           (t:(real)list)) =
           (t:(real)list) [5];
    !(h:real).
        (poly_add:(real)list->(real)list->(real)list)
        ((poly_cmul:real->(real)list->(real)list)
         ((real_of_num:num->real)0)
        [])
        [(h:real)] =
        [(h:real)] [6]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [poly_cmul; poly_add]),5;
    !(h:real) (t':(real)list).
        (!(h:real).
             (poly_add:(real)list->(real)list->(real)list)
             ((poly_cmul:real->(real)list->(real)list)
              ((real_of_num:num->real)0)
             (t':(real)list))
             ((CONS:real->(real)list->(real)list) (h:real)
             (t':(real)list)) =
             (CONS:real->(real)list->(real)list) (h:real)
             (t':(real)list))
        ==> (!(h':real).
                 (poly_add:(real)list->(real)list->(real)list)
                 ((poly_cmul:real->(real)list->(real)list)
                  ((real_of_num:num->real)0)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t':(real)list)))
                 ((CONS:real->(real)list->(real)list) (h':real)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t':(real)list))) =
                 (CONS:real->(real)list->(real)list) (h':real)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t':(real)list))) [7]
    proof
      let h be real;
      let t' be (real)list;
      assume !(h:real).
               (poly_add:(real)list->(real)list->(real)list)
               ((poly_cmul:real->(real)list->(real)list)
                ((real_of_num:num->real)0)
               (t':(real)list))
               ((CONS:real->(real)list->(real)list) (h:real)
               (t':(real)list)) =
               (CONS:real->(real)list->(real)list) (h:real)
               (t':(real)list) [8];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [poly_cmul;
  poly_add;
  NOT_CONS_NIL;
  HD;
  TL;
  REAL_ARITH (parse_term "(&0) * h + h' = h'")]),5,8;
    !(t:(real)list) (h:real).
        (poly_add:(real)list->(real)list->(real)list)
        ((poly_cmul:real->(real)list->(real)list)
         ((real_of_num:num->real)0)
        (t:(real)list))
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
        (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),5,6,7;
    !(h:real).
        (poly_add:(real)list->(real)list->(real)list)
        ((poly_cmul:real->(real)list->(real)list)
         ((real_of_num:num->real)0)
        (t:(real)list))
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
        (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "t:(real)list"), (parse_term "t:(real)list"))),5,9;
    (poly_add:(real)list->(real)list->(real)list)
    ((poly_cmul:real->(real)list->(real)list)
     ((real_of_num:num->real)0)
    (t:(real)list))
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
    (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "h:real"), (parse_term "h:real"))),5,10;
    (TL:(real)list->(real)list)
    ((CONS:real->(real)list->(real)list)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)0) (h:real))
     ((HD:(real)list->real)
     ((CONS:real->(real)list->(real)list) ((real_of_num:num->real)0)
     ((poly_mul:(real)list->(real)list->(real)list)
      [(real_of_num:num->real)1]
     ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))))))
    ((poly_add:(real)list->(real)list->(real)list)
     ((poly_cmul:real->(real)list->(real)list)
      ((real_of_num:num->real)0)
     (t:(real)list))
    ((TL:(real)list->(real)list)
    ((CONS:real->(real)list->(real)list) ((real_of_num:num->real)0)
    ((poly_mul:(real)list->(real)list->(real)list)
     [(real_of_num:num->real)1]
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))))))) =
    (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [TL; POLY_MUL_LID]),5,11;
    (TL:(real)list->(real)list)
    (if (CONS:real->(real)list->(real)list) ((real_of_num:num->real)0)
        ((poly_mul:(real)list->(real)list->(real)list)
         [(real_of_num:num->real)1]
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
        []
     then (CONS:real->(real)list->(real)list)
          ((real_mul:real->real->real) ((real_of_num:num->real)0)
          (h:real))
          ((poly_cmul:real->(real)list->(real)list)
           ((real_of_num:num->real)0)
          (t:(real)list))
     else (CONS:real->(real)list->(real)list)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)0)
           (h:real))
          ((HD:(real)list->real)
          ((CONS:real->(real)list->(real)list)
           ((real_of_num:num->real)0)
          ((poly_mul:(real)list->(real)list->(real)list)
           [(real_of_num:num->real)1]
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))))))
          ((poly_add:(real)list->(real)list->(real)list)
           ((poly_cmul:real->(real)list->(real)list)
            ((real_of_num:num->real)0)
           (t:(real)list))
          ((TL:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list)
           ((real_of_num:num->real)0)
          ((poly_mul:(real)list->(real)list->(real)list)
           [(real_of_num:num->real)1]
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))))))) =
    (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [NOT_CONS_NIL]),5,12;
    (TL:(real)list->(real)list)
    ((poly_add:(real)list->(real)list->(real)list)
     ((CONS:real->(real)list->(real)list)
      ((real_mul:real->real->real) ((real_of_num:num->real)0) (h:real))
     ((poly_cmul:real->(real)list->(real)list)
      ((real_of_num:num->real)0)
     (t:(real)list)))
    ((CONS:real->(real)list->(real)list) ((real_of_num:num->real)0)
    ((poly_mul:(real)list->(real)list->(real)list)
     [(real_of_num:num->real)1]
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))))) =
    (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [poly_add]),5,13;
    (TL:(real)list->(real)list)
    ((poly_add:(real)list->(real)list->(real)list)
     ((poly_cmul:real->(real)list->(real)list)
      ((real_of_num:num->real)0)
     ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
    ((CONS:real->(real)list->(real)list) ((real_of_num:num->real)0)
    ((poly_mul:(real)list->(real)list->(real)list)
     [(real_of_num:num->real)1]
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))))) =
    (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [poly_cmul]),5,14;
    (TL:(real)list->(real)list)
    (if [(real_of_num:num->real)1] = []
     then (poly_cmul:real->(real)list->(real)list)
          ((real_of_num:num->real)0)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
     else (poly_add:(real)list->(real)list->(real)list)
          ((poly_cmul:real->(real)list->(real)list)
           ((real_of_num:num->real)0)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
          ((CONS:real->(real)list->(real)list)
           ((real_of_num:num->real)0)
          ((poly_mul:(real)list->(real)list->(real)list)
           [(real_of_num:num->real)1]
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))))) =
    (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [NOT_CONS_NIL]),5,15;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [poly_mul]),5,16;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
|miz}));;

let HD_POLY_MUL_X = Miz3_inline.prove
 (`!p. HD ([&0;&1] ** p) = &0`,
  ("@binding:Library/poly.ml:1407:4:HD_POLY_MUL_X:0", {miz|!(p:(real)list).
    (HD:(real)list->real)
    ((poly_mul:(real)list->(real)list->(real)list)
     [(real_of_num:num->real)0; (real_of_num:num->real)1]
    (p:(real)list)) =
    (real_of_num:num->real)0 [1]
proof
  (HD:(real)list->real)
  ((poly_mul:(real)list->(real)list->(real)list)
   [(real_of_num:num->real)0; (real_of_num:num->real)1]
  []) =
  (real_of_num:num->real)0 [2] by SIMP_TAC
  [poly_mul;
  NOT_CONS_NIL;
  poly_cmul;
  poly_add;
  HD;
  REAL_ARITH (parse_term "&0 * h + &0 = &0")];
  !(h:real) (t:(real)list).
      (HD:(real)list->real)
      ((poly_mul:(real)list->(real)list->(real)list)
       [(real_of_num:num->real)0; (real_of_num:num->real)1]
      (t:(real)list)) =
      (real_of_num:num->real)0
      ==> (HD:(real)list->real)
          ((poly_mul:(real)list->(real)list->(real)list)
           [(real_of_num:num->real)0; (real_of_num:num->real)1]
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
          (real_of_num:num->real)0 [3]
  proof
    let h be real;
    let t be (real)list;
    assume (HD:(real)list->real)
           ((poly_mul:(real)list->(real)list->(real)list)
            [(real_of_num:num->real)0; (real_of_num:num->real)1]
           (t:(real)list)) =
           (real_of_num:num->real)0 [4];
  qed by MIZ3_HOL_CONTEXT [""] (SIMP_TAC
  [poly_mul;
  NOT_CONS_NIL;
  poly_cmul;
  poly_add;
  HD;
  REAL_ARITH (parse_term "&0 * h + &0 = &0")]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let TL_POLY_EXP_X_SUC = Miz3_inline.prove
 (`!n . TL (poly_exp [&0;&1] (SUC n)) = poly_exp [&0;&1] n`,
   ("@binding:Library/poly.ml:1413:4:TL_POLY_EXP_X_SUC:0", {miz|!(n:num).
    (TL:(real)list->(real)list)
    ((poly_exp:(real)list->num->(real)list)
     [(real_of_num:num->real)0; (real_of_num:num->real)1]
    ((SUC:num->num) (n:num))) =
    (poly_exp:(real)list->num->(real)list)
    [(real_of_num:num->real)0; (real_of_num:num->real)1]
    (n:num) [1] by SIMP_TAC [poly_exp; TL_POLY_MUL_X];
|miz}));;

let HD_POLY_EXP_X_SUC = Miz3_inline.prove
 (`!n . HD (poly_exp [&0;&1] (SUC n)) = &0`,
  ("@binding:Library/poly.ml:1417:4:HD_POLY_EXP_X_SUC:0", {miz|!(n:num).
    (HD:(real)list->real)
    ((poly_exp:(real)list->num->(real)list)
     [(real_of_num:num->real)0; (real_of_num:num->real)1]
    ((SUC:num->num) (n:num))) =
    (real_of_num:num->real)0 [1]
proof
  (HD:(real)list->real)
  ((poly_exp:(real)list->num->(real)list)
   [(real_of_num:num->real)0; (real_of_num:num->real)1]
  ((SUC:num->num) 0)) =
  (real_of_num:num->real)0 [2] by SIMP_TAC
  [poly_exp;
  poly_add;
  HD;
  TL;
  poly_cmul;
  poly_mul;
  NOT_CONS_NIL;
  REAL_ARITH (parse_term "&0 * &1 + &0 = &0")];
  !(n:num).
      (HD:(real)list->real)
      ((poly_exp:(real)list->num->(real)list)
       [(real_of_num:num->real)0; (real_of_num:num->real)1]
      ((SUC:num->num) (n:num))) =
      (real_of_num:num->real)0
      ==> (HD:(real)list->real)
          ((poly_exp:(real)list->num->(real)list)
           [(real_of_num:num->real)0; (real_of_num:num->real)1]
          ((SUC:num->num) ((SUC:num->num) (n:num)))) =
          (real_of_num:num->real)0 [3]
  proof
    let n be num;
    assume (HD:(real)list->real)
           ((poly_exp:(real)list->num->(real)list)
            [(real_of_num:num->real)0; (real_of_num:num->real)1]
           ((SUC:num->num) (n:num))) =
           (real_of_num:num->real)0 [4];
  qed by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [poly_exp; HD_POLY_MUL_X]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let HD_POLY_ADD = Miz3_inline.prove
 (`!p1 p2. ~(p1 = []) /\ ~(p2 = []) ==> HD (p1 ++ p2) = (HD p1) + (HD p2)`,
   ("@binding:Library/poly.ml:1424:4:HD_POLY_ADD:0", {miz|!(p1:(real)list) (p2:(real)list).
    ~((p1:(real)list) = []) /\ ~((p2:(real)list) = [])
    ==> (HD:(real)list->real)
        ((poly_add:(real)list->(real)list->(real)list) (p1:(real)list)
        (p2:(real)list)) =
        (real_add:real->real->real)
        ((HD:(real)list->real) (p1:(real)list))
        ((HD:(real)list->real) (p2:(real)list)) [1]
proof
  (((!) :((real)list->bool)->bool)
   (\(p2 :(real)list).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
          (NIL :(real)list))))
       (((~) :bool->bool)
        ((((=) :(real)list->(real)list->bool) (p2 :(real)list))
         (NIL :(real)list)))))
     ((((=) :real->real->bool)
       ((HD :(real)list->real)
        (((poly_add :(real)list->(real)list->(real)list)
          (NIL :(real)list)) (p2 :(real)list))))
      (((real_add :real->real->real)
        ((HD :(real)list->real) (NIL :(real)list)))
       ((HD :(real)list->real) (p2 :(real)list))))))) [2] by SIMP_TAC [];
  !(h:real) (t:(real)list).
      (!(p2:(real)list).
           ~((t:(real)list) = []) /\ ~((p2:(real)list) = [])
           ==> (HD:(real)list->real)
               ((poly_add:(real)list->(real)list->(real)list)
                (t:(real)list)
               (p2:(real)list)) =
               (real_add:real->real->real)
               ((HD:(real)list->real) (t:(real)list))
               ((HD:(real)list->real) (p2:(real)list)))
      ==> (!(p2:(real)list).
               ~((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list) =
                 []) /\
               ~((p2:(real)list) = [])
               ==> (HD:(real)list->real)
                   ((poly_add:(real)list->(real)list->(real)list)
                    ((CONS:real->(real)list->(real)list) (h:real)
                    (t:(real)list))
                   (p2:(real)list)) =
                   (real_add:real->real->real)
                   ((HD:(real)list->real)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   ((HD:(real)list->real) (p2:(real)list))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(p2:(real)list).
               ~((t:(real)list) = []) /\ ~((p2:(real)list) = [])
               ==> (HD:(real)list->real)
                   ((poly_add:(real)list->(real)list->(real)list)
                    (t:(real)list)
                   (p2:(real)list)) =
                   (real_add:real->real->real)
                   ((HD:(real)list->real) (t:(real)list))
                   ((HD:(real)list->real) (p2:(real)list)) [4];
    ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :(real)list->(real)list->bool)
       (((CONS :real->(real)list->(real)list) (h :real))
        (t :(real)list))) (NIL :(real)list))))
    (((~) :bool->bool)
    ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
     (NIL :(real)list)))))
    ((((=) :real->real->bool)
    ((HD :(real)list->real)
    (((poly_add :(real)list->(real)list->(real)list)
      (((CONS :real->(real)list->(real)list) (h :real))
       (t :(real)list))) (NIL :(real)list))))
    (((real_add :real->real->real)
    ((HD :(real)list->real)
     (((CONS :real->(real)list->(real)list) (h :real)) (t :(real)list))))
    ((HD :(real)list->real) (NIL :(real)list))))) [5]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC []),4;
    !(h':real) (t':(real)list).
        (~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
           []) /\
         ~((t':(real)list) = [])
         ==> (HD:(real)list->real)
             ((poly_add:(real)list->(real)list->(real)list)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list))
             (t':(real)list)) =
             (real_add:real->real->real)
             ((HD:(real)list->real)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)))
             ((HD:(real)list->real) (t':(real)list)))
        ==> ~((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list) =
              []) /\
            ~((CONS:real->(real)list->(real)list) (h':real)
              (t':(real)list) =
              [])
        ==> (HD:(real)list->real)
            ((poly_add:(real)list->(real)list->(real)list)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))
            ((CONS:real->(real)list->(real)list) (h':real)
            (t':(real)list))) =
            (real_add:real->real->real)
            ((HD:(real)list->real)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)))
            ((HD:(real)list->real)
            ((CONS:real->(real)list->(real)list) (h':real)
            (t':(real)list))) [6]
    proof
      let h' be real;
      let t' be (real)list;
      assume ~((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list) =
               []) /\
             ~((t':(real)list) = [])
             ==> (HD:(real)list->real)
                 ((poly_add:(real)list->(real)list->(real)list)
                  ((CONS:real->(real)list->(real)list) (h:real)
                  (t:(real)list))
                 (t':(real)list)) =
                 (real_add:real->real->real)
                 ((HD:(real)list->real)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list)))
                 ((HD:(real)list->real) (t':(real)list)) [7];
      (HD:(real)list->real)
      ((CONS:real->(real)list->(real)list)
       ((real_add:real->real->real) (h:real)
       ((HD:(real)list->real)
       ((CONS:real->(real)list->(real)list) (h':real) (t':(real)list))))
      ((poly_add:(real)list->(real)list->(real)list) (t:(real)list)
      ((TL:(real)list->(real)list)
      ((CONS:real->(real)list->(real)list) (h':real) (t':(real)list))))) =
      (real_add:real->real->real)
      ((HD:(real)list->real)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
      ((HD:(real)list->real)
      ((CONS:real->(real)list->(real)list) (h':real) (t':(real)list))) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [HD]),4,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [NOT_CONS_NIL; poly_add]),4,7,8;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let HD_POLY_CMUL = Miz3_inline.prove
 (`!x p . ~(p = []) ==> HD (x ## p) = x * (HD p)`,
  ("@binding:Library/poly.ml:1436:4:HD_POLY_CMUL:0", {miz|!(x:real) (p:(real)list).
    ~((p:(real)list) = [])
    ==> (HD:(real)list->real)
        ((poly_cmul:real->(real)list->(real)list) (x:real)
        (p:(real)list)) =
        (real_mul:real->real->real) (x:real)
        ((HD:(real)list->real) (p:(real)list)) [1]
proof
  let x be real;
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
      (NIL :(real)list))))
   ((((=) :real->real->bool)
     ((HD :(real)list->real)
      (((poly_cmul :real->(real)list->(real)list) (x :real))
       (NIL :(real)list))))
    (((real_mul :real->real->real) (x :real))
     ((HD :(real)list->real) (NIL :(real)list))))) [2] by SIMP_TAC [];
  !(h:real) (t:(real)list).
      (~((t:(real)list) = [])
       ==> (HD:(real)list->real)
           ((poly_cmul:real->(real)list->(real)list) (x:real)
           (t:(real)list)) =
           (real_mul:real->real->real) (x:real)
           ((HD:(real)list->real) (t:(real)list)))
      ==> ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
      ==> (HD:(real)list->real)
          ((poly_cmul:real->(real)list->(real)list) (x:real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
          (real_mul:real->real->real) (x:real)
          ((HD:(real)list->real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume ~((t:(real)list) = [])
           ==> (HD:(real)list->real)
               ((poly_cmul:real->(real)list->(real)list) (x:real)
               (t:(real)list)) =
               (real_mul:real->real->real) (x:real)
               ((HD:(real)list->real) (t:(real)list)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [NOT_CONS_NIL; poly_cmul; HD]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let TL_POLY_CMUL = Miz3_inline.prove
 (`!x p . ~(p = []) ==> TL (x ## p) = x ## (TL p)`,
  ("@binding:Library/poly.ml:1441:4:TL_POLY_CMUL:0", {miz|!(x:real) (p:(real)list).
    ~((p:(real)list) = [])
    ==> (TL:(real)list->(real)list)
        ((poly_cmul:real->(real)list->(real)list) (x:real)
        (p:(real)list)) =
        (poly_cmul:real->(real)list->(real)list) (x:real)
        ((TL:(real)list->(real)list) (p:(real)list)) [1]
proof
  let x be real;
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
      (NIL :(real)list))))
   ((((=) :(real)list->(real)list->bool)
     ((TL :(real)list->(real)list)
      (((poly_cmul :real->(real)list->(real)list) (x :real))
       (NIL :(real)list))))
    (((poly_cmul :real->(real)list->(real)list) (x :real))
     ((TL :(real)list->(real)list) (NIL :(real)list))))) [2]
    by SIMP_TAC [];
  !(h:real) (t:(real)list).
      (~((t:(real)list) = [])
       ==> (TL:(real)list->(real)list)
           ((poly_cmul:real->(real)list->(real)list) (x:real)
           (t:(real)list)) =
           (poly_cmul:real->(real)list->(real)list) (x:real)
           ((TL:(real)list->(real)list) (t:(real)list)))
      ==> ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
      ==> (TL:(real)list->(real)list)
          ((poly_cmul:real->(real)list->(real)list) (x:real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
          (poly_cmul:real->(real)list->(real)list) (x:real)
          ((TL:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume ~((t:(real)list) = [])
           ==> (TL:(real)list->(real)list)
               ((poly_cmul:real->(real)list->(real)list) (x:real)
               (t:(real)list)) =
               (poly_cmul:real->(real)list->(real)list) (x:real)
               ((TL:(real)list->(real)list) (t:(real)list)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [NOT_CONS_NIL; poly_cmul; TL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let HD_POLY_MUL = Miz3_inline.prove
 (`!p1 p2 . ~(p1 = []) /\ ~(p2 = [])  ==> HD (p1 ** p2) = (HD p1) * (HD p2)`,
  ("@binding:Library/poly.ml:1446:4:HD_POLY_MUL:0", {miz|!(p1:(real)list) (p2:(real)list).
    ~((p1:(real)list) = []) /\ ~((p2:(real)list) = [])
    ==> (HD:(real)list->real)
        ((poly_mul:(real)list->(real)list->(real)list) (p1:(real)list)
        (p2:(real)list)) =
        (real_mul:real->real->real)
        ((HD:(real)list->real) (p1:(real)list))
        ((HD:(real)list->real) (p2:(real)list)) [1]
proof
  (((!) :((real)list->bool)->bool)
   (\(p2 :(real)list).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
          (NIL :(real)list))))
       (((~) :bool->bool)
        ((((=) :(real)list->(real)list->bool) (p2 :(real)list))
         (NIL :(real)list)))))
     ((((=) :real->real->bool)
       ((HD :(real)list->real)
        (((poly_mul :(real)list->(real)list->(real)list)
          (NIL :(real)list)) (p2 :(real)list))))
      (((real_mul :real->real->real)
        ((HD :(real)list->real) (NIL :(real)list)))
       ((HD :(real)list->real) (p2 :(real)list))))))) [2] by SIMP_TAC [];
  !(h:real) (t:(real)list).
      (!(p2:(real)list).
           ~((t:(real)list) = []) /\ ~((p2:(real)list) = [])
           ==> (HD:(real)list->real)
               ((poly_mul:(real)list->(real)list->(real)list)
                (t:(real)list)
               (p2:(real)list)) =
               (real_mul:real->real->real)
               ((HD:(real)list->real) (t:(real)list))
               ((HD:(real)list->real) (p2:(real)list)))
      ==> (!(p2:(real)list).
               ~((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list) =
                 []) /\
               ~((p2:(real)list) = [])
               ==> (HD:(real)list->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    ((CONS:real->(real)list->(real)list) (h:real)
                    (t:(real)list))
                   (p2:(real)list)) =
                   (real_mul:real->real->real)
                   ((HD:(real)list->real)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   ((HD:(real)list->real) (p2:(real)list))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(p2:(real)list).
               ~((t:(real)list) = []) /\ ~((p2:(real)list) = [])
               ==> (HD:(real)list->real)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    (t:(real)list)
                   (p2:(real)list)) =
                   (real_mul:real->real->real)
                   ((HD:(real)list->real) (t:(real)list))
                   ((HD:(real)list->real) (p2:(real)list)) [4];
    ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :(real)list->(real)list->bool)
       (((CONS :real->(real)list->(real)list) (h :real))
        (t :(real)list))) (NIL :(real)list))))
    (((~) :bool->bool)
    ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
     (NIL :(real)list)))))
    ((((=) :real->real->bool)
    ((HD :(real)list->real)
    (((poly_mul :(real)list->(real)list->(real)list)
      (((CONS :real->(real)list->(real)list) (h :real))
       (t :(real)list))) (NIL :(real)list))))
    (((real_mul :real->real->real)
    ((HD :(real)list->real)
     (((CONS :real->(real)list->(real)list) (h :real)) (t :(real)list))))
    ((HD :(real)list->real) (NIL :(real)list))))) [5]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC []),4;
    !(h':real) (t':(real)list).
        (~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
           []) /\
         ~((t':(real)list) = [])
         ==> (HD:(real)list->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list))
             (t':(real)list)) =
             (real_mul:real->real->real)
             ((HD:(real)list->real)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)))
             ((HD:(real)list->real) (t':(real)list)))
        ==> ~((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list) =
              []) /\
            ~((CONS:real->(real)list->(real)list) (h':real)
              (t':(real)list) =
              [])
        ==> (HD:(real)list->real)
            ((poly_mul:(real)list->(real)list->(real)list)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))
            ((CONS:real->(real)list->(real)list) (h':real)
            (t':(real)list))) =
            (real_mul:real->real->real)
            ((HD:(real)list->real)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)))
            ((HD:(real)list->real)
            ((CONS:real->(real)list->(real)list) (h':real)
            (t':(real)list))) [6]
    proof
      let h' be real;
      let t' be (real)list;
      assume ~((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list) =
               []) /\
             ~((t':(real)list) = [])
             ==> (HD:(real)list->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  ((CONS:real->(real)list->(real)list) (h:real)
                  (t:(real)list))
                 (t':(real)list)) =
                 (real_mul:real->real->real)
                 ((HD:(real)list->real)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list)))
                 ((HD:(real)list->real) (t':(real)list)) [7];
      (t:(real)list) = []
      ==> (HD:(real)list->real)
          (if (t:(real)list) = []
           then (poly_cmul:real->(real)list->(real)list) (h:real)
                ((CONS:real->(real)list->(real)list) (h':real)
                (t':(real)list))
           else (poly_add:(real)list->(real)list->(real)list)
                ((poly_cmul:real->(real)list->(real)list) (h:real)
                ((CONS:real->(real)list->(real)list) (h':real)
                (t':(real)list)))
                ((CONS:real->(real)list->(real)list)
                 ((real_of_num:num->real)0)
                ((poly_mul:(real)list->(real)list->(real)list)
                 (t:(real)list)
                ((CONS:real->(real)list->(real)list) (h':real)
                (t':(real)list))))) =
          (real_mul:real->real->real)
          ((HD:(real)list->real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
          ((HD:(real)list->real)
          ((CONS:real->(real)list->(real)list) (h':real)
          (t':(real)list))) [8]
      proof
        assume (t:(real)list) = [] [9];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [poly_cmul; HD]),4,7,9;
      ~((t:(real)list) = [])
      ==> (HD:(real)list->real)
          (if (t:(real)list) = []
           then (poly_cmul:real->(real)list->(real)list) (h:real)
                ((CONS:real->(real)list->(real)list) (h':real)
                (t':(real)list))
           else (poly_add:(real)list->(real)list->(real)list)
                ((poly_cmul:real->(real)list->(real)list) (h:real)
                ((CONS:real->(real)list->(real)list) (h':real)
                (t':(real)list)))
                ((CONS:real->(real)list->(real)list)
                 ((real_of_num:num->real)0)
                ((poly_mul:(real)list->(real)list->(real)list)
                 (t:(real)list)
                ((CONS:real->(real)list->(real)list) (h':real)
                (t':(real)list))))) =
          (real_mul:real->real->real)
          ((HD:(real)list->real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
          ((HD:(real)list->real)
          ((CONS:real->(real)list->(real)list) (h':real)
          (t':(real)list))) [10]
      proof
        assume ~((t:(real)list) = []) [11];
        (real_add:real->real->real)
        ((real_mul:real->real->real) (h:real) (h':real))
        ((real_of_num:num->real)0) =
        (real_mul:real->real->real) (h:real) (h':real) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),4,7,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [poly_cmul; poly_add; NOT_CONS_NIL; HD]),4,7,11,12;
      (HD:(real)list->real)
      (if (t:(real)list) = []
       then (poly_cmul:real->(real)list->(real)list) (h:real)
            ((CONS:real->(real)list->(real)list) (h':real)
            (t':(real)list))
       else (poly_add:(real)list->(real)list->(real)list)
            ((poly_cmul:real->(real)list->(real)list) (h:real)
            ((CONS:real->(real)list->(real)list) (h':real)
            (t':(real)list)))
            ((CONS:real->(real)list->(real)list)
             ((real_of_num:num->real)0)
            ((poly_mul:(real)list->(real)list->(real)list)
             (t:(real)list)
            ((CONS:real->(real)list->(real)list) (h':real)
            (t':(real)list))))) =
      (real_mul:real->real->real)
      ((HD:(real)list->real)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
      ((HD:(real)list->real)
      ((CONS:real->(real)list->(real)list) (h':real) (t':(real)list))) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "(t:(real)list) = []")),4,7,8,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [NOT_CONS_NIL; poly_mul]),4,7,13;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let HD_POLY_EXP = Miz3_inline.prove
 (`!n p . ~(p = []) ==> HD (poly_exp p n) = (HD p) pow n`,
  ("@binding:Library/poly.ml:1460:4:HD_POLY_EXP:0", {miz|!(n:num) (p:(real)list).
    ~((p:(real)list) = [])
    ==> (HD:(real)list->real)
        ((poly_exp:(real)list->num->(real)list) (p:(real)list) (n:num)) =
        (real_pow:real->num->real)
        ((HD:(real)list->real) (p:(real)list))
        (n:num) [1]
proof
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
      (NIL :(real)list))))
   ((((=) :real->real->bool)
     ((HD :(real)list->real)
      (((CONS :real->(real)list->(real)list)
        ((real_of_num :num->real)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       (NIL :(real)list))))
    (((real_pow :real->num->real)
      ((HD :(real)list->real) (NIL :(real)list)))
     ((NUMERAL :num->num) (_0 :num))))) [2] by SIMP_TAC [];
  !(h:real) (t:(real)list).
      (~((t:(real)list) = [])
       ==> (HD:(real)list->real) [(real_of_num:num->real)1] =
           (real_pow:real->num->real)
           ((HD:(real)list->real) (t:(real)list))
           0)
      ==> ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
      ==> (HD:(real)list->real) [(real_of_num:num->real)1] =
          (real_pow:real->num->real)
          ((HD:(real)list->real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
          0 [3]
  proof
    let h be real;
    let t be (real)list;
    assume ~((t:(real)list) = [])
           ==> (HD:(real)list->real) [(real_of_num:num->real)1] =
               (real_pow:real->num->real)
               ((HD:(real)list->real) (t:(real)list))
               0 [4];
  qed by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [HD; pow]),4;
  !(p:(real)list).
      ~((p:(real)list) = [])
      ==> (HD:(real)list->real) [(real_of_num:num->real)1] =
          (real_pow:real->num->real)
          ((HD:(real)list->real) (p:(real)list))
          0 [5] by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !(p:(real)list).
      ~((p:(real)list) = [])
      ==> (HD:(real)list->real)
          ((poly_exp:(real)list->num->(real)list) (p:(real)list) 0) =
          (real_pow:real->num->real)
          ((HD:(real)list->real) (p:(real)list))
          0 [6] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [poly_exp]),5;
  !(n:num).
      (!(p:(real)list).
           ~((p:(real)list) = [])
           ==> (HD:(real)list->real)
               ((poly_exp:(real)list->num->(real)list) (p:(real)list)
               (n:num)) =
               (real_pow:real->num->real)
               ((HD:(real)list->real) (p:(real)list))
               (n:num))
      ==> (!(p:(real)list).
               ~((p:(real)list) = [])
               ==> (HD:(real)list->real)
                   ((poly_exp:(real)list->num->(real)list)
                    (p:(real)list)
                   ((SUC:num->num) (n:num))) =
                   (real_pow:real->num->real)
                   ((HD:(real)list->real) (p:(real)list))
                   ((SUC:num->num) (n:num))) [7]
  proof
    let n be num;
    assume !(p:(real)list).
               ~((p:(real)list) = [])
               ==> (HD:(real)list->real)
                   ((poly_exp:(real)list->num->(real)list)
                    (p:(real)list)
                   (n:num)) =
                   (real_pow:real->num->real)
                   ((HD:(real)list->real) (p:(real)list))
                   (n:num) [8];
    ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
      (NIL :(real)list))))
    ((((=) :real->real->bool)
     ((HD :(real)list->real)
      (((poly_mul :(real)list->(real)list->(real)list)
        (NIL :(real)list))
       (((poly_exp :(real)list->num->(real)list) (NIL :(real)list))
        (n :num)))))
    (((real_pow :real->num->real)
      ((HD :(real)list->real) (NIL :(real)list)))
     ((SUC :num->num) (n :num))))) [9]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC []),8;
    !(h:real) (t:(real)list).
        (~((t:(real)list) = [])
         ==> (HD:(real)list->real)
             ((poly_mul:(real)list->(real)list->(real)list)
              (t:(real)list)
             ((poly_exp:(real)list->num->(real)list) (t:(real)list)
             (n:num))) =
             (real_pow:real->num->real)
             ((HD:(real)list->real) (t:(real)list))
             ((SUC:num->num) (n:num)))
        ==> ~((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list) =
              [])
        ==> (HD:(real)list->real)
            ((poly_mul:(real)list->(real)list->(real)list)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))
            ((poly_exp:(real)list->num->(real)list)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))
            (n:num))) =
            (real_pow:real->num->real)
            ((HD:(real)list->real)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)))
            ((SUC:num->num) (n:num)) [10]
    proof
      let h be real;
      let t be (real)list;
      assume ~((t:(real)list) = [])
             ==> (HD:(real)list->real)
                 ((poly_mul:(real)list->(real)list->(real)list)
                  (t:(real)list)
                 ((poly_exp:(real)list->num->(real)list) (t:(real)list)
                 (n:num))) =
                 (real_pow:real->num->real)
                 ((HD:(real)list->real) (t:(real)list))
                 ((SUC:num->num) (n:num)) [11];
      (t:(real)list) = []
      ==> (HD:(real)list->real)
          (if (t:(real)list) = []
           then (poly_cmul:real->(real)list->(real)list) (h:real)
                ((poly_exp:(real)list->num->(real)list) [(h:real)]
                (n:num))
           else (poly_add:(real)list->(real)list->(real)list)
                ((poly_cmul:real->(real)list->(real)list) (h:real)
                ((poly_exp:(real)list->num->(real)list)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list))
                (n:num)))
                ((CONS:real->(real)list->(real)list)
                 ((real_of_num:num->real)0)
                ((poly_mul:(real)list->(real)list->(real)list)
                 (t:(real)list)
                ((poly_exp:(real)list->num->(real)list)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list))
                (n:num))))) =
          (real_pow:real->num->real) (h:real) ((SUC:num->num) (n:num)) [12]
      proof
        assume (t:(real)list) = [] [13];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC
  [HD_POLY_CMUL;
  NOT_POLY_CMUL_NIL;
  NOT_POLY_EXP_NIL;
  NOT_CONS_NIL;
  HD;
  GSYM pow]),8,11,13;
      ~((t:(real)list) = [])
      ==> (HD:(real)list->real)
          (if (t:(real)list) = []
           then (poly_cmul:real->(real)list->(real)list) (h:real)
                ((poly_exp:(real)list->num->(real)list) [(h:real)]
                (n:num))
           else (poly_add:(real)list->(real)list->(real)list)
                ((poly_cmul:real->(real)list->(real)list) (h:real)
                ((poly_exp:(real)list->num->(real)list)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list))
                (n:num)))
                ((CONS:real->(real)list->(real)list)
                 ((real_of_num:num->real)0)
                ((poly_mul:(real)list->(real)list->(real)list)
                 (t:(real)list)
                ((poly_exp:(real)list->num->(real)list)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list))
                (n:num))))) =
          (real_pow:real->num->real) (h:real) ((SUC:num->num) (n:num)) [14]
      proof
        assume ~((t:(real)list) = []) [15];
        (real_add:real->real->real)
        ((real_pow:real->num->real) (h:real) ((SUC:num->num) (n:num)))
        ((real_of_num:num->real)0) =
        (real_pow:real->num->real) (h:real) ((SUC:num->num) (n:num)) [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),8,11,15;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [NOT_POLY_CMUL_NIL;
  NOT_POLY_EXP_NIL;
  NOT_CONS_NIL;
  HD_POLY_ADD;
  HD;
  HD_POLY_CMUL;
  GSYM pow]),8,11,15,16;
      (HD:(real)list->real)
      (if (t:(real)list) = []
       then (poly_cmul:real->(real)list->(real)list) (h:real)
            ((poly_exp:(real)list->num->(real)list) [(h:real)] (n:num))
       else (poly_add:(real)list->(real)list->(real)list)
            ((poly_cmul:real->(real)list->(real)list) (h:real)
            ((poly_exp:(real)list->num->(real)list)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))
            (n:num)))
            ((CONS:real->(real)list->(real)list)
             ((real_of_num:num->real)0)
            ((poly_mul:(real)list->(real)list->(real)list)
             (t:(real)list)
            ((poly_exp:(real)list->num->(real)list)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))
            (n:num))))) =
      (real_pow:real->num->real) (h:real) ((SUC:num->num) (n:num)) [17]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "(t:(real)list) = []")),8,11,12,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [HD; GSYM pow; NOT_CONS_NIL; poly_mul]),8,11,17;
    !(p:(real)list).
        ~((p:(real)list) = [])
        ==> (HD:(real)list->real)
            ((poly_mul:(real)list->(real)list->(real)list)
             (p:(real)list)
            ((poly_exp:(real)list->num->(real)list) (p:(real)list)
            (n:num))) =
            (real_pow:real->num->real)
            ((HD:(real)list->real) (p:(real)list))
            ((SUC:num->num) (n:num)) [18]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),8,9,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [poly_exp]),8,18;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),6,7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Additional general lemmas.                                                *)
(* ------------------------------------------------------------------------- *)

let POLY_ADD_IDENT = Miz3_inline.prove
 (`neutral (++) = []`,
  ("@binding:Library/poly.ml:1481:4:POLY_ADD_IDENT:0", {miz|(neutral:((real)list->(real)list->(real)list)->(real)list)
(poly_add:(real)list->(real)list->(real)list) =
[] [1]
proof
  ((((==>) :bool->bool->bool)
    (((!) :((real)list->bool)->bool)
     (\(x :(real)list).
      ((((==>) :bool->bool->bool)
        (((!) :((real)list->bool)->bool)
         (\(y :(real)list).
          ((((/\) :bool->bool->bool)
            ((((=) :(real)list->(real)list->bool)
              (((poly_add :(real)list->(real)list->(real)list)
                (x :(real)list)) (y :(real)list))) (y :(real)list)))
           ((((=) :(real)list->(real)list->bool)
             (((poly_add :(real)list->(real)list->(real)list)
               (y :(real)list)) (x :(real)list))) (y :(real)list))))))
       (((!) :((real)list->bool)->bool)
        (\(y :(real)list).
         ((((/\) :bool->bool->bool)
           ((((=) :(real)list->(real)list->bool)
             (((poly_add :(real)list->(real)list->(real)list)
               (NIL :(real)list)) (y :(real)list))) (y :(real)list)))
          ((((=) :(real)list->(real)list->bool)
            (((poly_add :(real)list->(real)list->(real)list)
              (y :(real)list)) (NIL :(real)list))) (y :(real)list)))))))))
   ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
    (NIL :(real)list))) [2] by SIMP_TAC [];
  !(h:real) (t:(real)list).
      ((!(x:(real)list).
            (!(y:(real)list).
                 (poly_add:(real)list->(real)list->(real)list)
                 (x:(real)list)
                 (y:(real)list) =
                 (y:(real)list) /\
                 (poly_add:(real)list->(real)list->(real)list)
                 (y:(real)list)
                 (x:(real)list) =
                 (y:(real)list))
            ==> (!(y:(real)list).
                     (poly_add:(real)list->(real)list->(real)list)
                     (t:(real)list)
                     (y:(real)list) =
                     (y:(real)list) /\
                     (poly_add:(real)list->(real)list->(real)list)
                     (y:(real)list)
                     (t:(real)list) =
                     (y:(real)list)))
       ==> (t:(real)list) = [])
      ==> (!(x:(real)list).
               (!(y:(real)list).
                    (poly_add:(real)list->(real)list->(real)list)
                    (x:(real)list)
                    (y:(real)list) =
                    (y:(real)list) /\
                    (poly_add:(real)list->(real)list->(real)list)
                    (y:(real)list)
                    (x:(real)list) =
                    (y:(real)list))
               ==> (!(y:(real)list).
                        (poly_add:(real)list->(real)list->(real)list)
                        ((CONS:real->(real)list->(real)list) (h:real)
                        (t:(real)list))
                        (y:(real)list) =
                        (y:(real)list) /\
                        (poly_add:(real)list->(real)list->(real)list)
                        (y:(real)list)
                        ((CONS:real->(real)list->(real)list) (h:real)
                        (t:(real)list)) =
                        (y:(real)list)))
      ==> (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
          [] [3]
  proof
    let h be real;
    let t be (real)list;
    assume (!(x:(real)list).
                (!(y:(real)list).
                     (poly_add:(real)list->(real)list->(real)list)
                     (x:(real)list)
                     (y:(real)list) =
                     (y:(real)list) /\
                     (poly_add:(real)list->(real)list->(real)list)
                     (y:(real)list)
                     (x:(real)list) =
                     (y:(real)list))
                ==> (!(y:(real)list).
                         (poly_add:(real)list->(real)list->(real)list)
                         (t:(real)list)
                         (y:(real)list) =
                         (y:(real)list) /\
                         (poly_add:(real)list->(real)list->(real)list)
                         (y:(real)list)
                         (t:(real)list) =
                         (y:(real)list)))
           ==> (t:(real)list) = [] [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (exec_tactic "let l1 =\n  ASSUME\n    (parse_term\n       \"!x. (!y. x ++ y = y /\\\\ y ++ x = y)\\n                     ==> (!y. (CONS h t) ++ y = y /\\\\ y ++ (CONS h t) = y)\") in\nlet l2 = SPEC (parse_term \"[]:(real)list\") l1 in\nlet l3 = SIMP_RULE [POLY_ADD_CLAUSES] l2 in\nlet l4 = SPEC (parse_term \"[]:(real)list\") l3 in\nlet l5 = CONJUNCT1 l4 in\nlet l6 = SIMP_RULE [POLY_ADD_CLAUSES; NOT_CONS_NIL] l5 in\nlet l7 = NOT_INTRO (DISCH_ALL l6) in SIMP_TAC [l7]"),4;
  !(_132972:(real)list).
      (!(x:(real)list).
           (!(y:(real)list).
                (poly_add:(real)list->(real)list->(real)list)
                (x:(real)list)
                (y:(real)list) =
                (y:(real)list) /\
                (poly_add:(real)list->(real)list->(real)list)
                (y:(real)list)
                (x:(real)list) =
                (y:(real)list))
           ==> (!(y:(real)list).
                    (poly_add:(real)list->(real)list->(real)list)
                    (_132972:(real)list)
                    (y:(real)list) =
                    (y:(real)list) /\
                    (poly_add:(real)list->(real)list->(real)list)
                    (y:(real)list)
                    (_132972:(real)list) =
                    (y:(real)list)))
      ==> (_132972:(real)list) = [] [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  (@(x:(real)list).
       !(y:(real)list).
           (poly_add:(real)list->(real)list->(real)list) (x:(real)list)
           (y:(real)list) =
           (y:(real)list) /\
           (poly_add:(real)list->(real)list->(real)list) (y:(real)list)
           (x:(real)list) =
           (y:(real)list)) =
  [] [6] by MIZ3_HOL_BRANCHES [] 1 (SELECT_ELIM_TAC),5;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [neutral]),6;
|miz}));;

let POLY_ADD_NEUTRAL = Miz3_inline.prove
 (`!x. neutral (++) ++ x = x`,
  ("@binding:Library/poly.ml:1494:4:POLY_ADD_NEUTRAL:0", {miz|!(x:(real)list).
    (poly_add:(real)list->(real)list->(real)list)
    ((neutral:((real)list->(real)list->(real)list)->(real)list)
    (poly_add:(real)list->(real)list->(real)list))
    (x:(real)list) =
    (x:(real)list) [1] by SIMP_TAC [POLY_ADD_IDENT; POLY_ADD_CLAUSES];
|miz}));;

let MONOIDAL_POLY_ADD = Miz3_inline.prove
 (`monoidal poly_add`,
  ("@binding:Library/poly.ml:1498:4:MONOIDAL_POLY_ADD:0", {miz|(monoidal:((real)list->(real)list->(real)list)->bool)
(poly_add:(real)list->(real)list->(real)list) [1]
proof
  (!(x:(real)list) (y:(real)list).
       (poly_add:(real)list->(real)list->(real)list) (x:(real)list)
       (y:(real)list) =
       (poly_add:(real)list->(real)list->(real)list) (y:(real)list)
       (x:(real)list)) /\
  (!(x:(real)list) (y:(real)list) (z:(real)list).
       (poly_add:(real)list->(real)list->(real)list) (x:(real)list)
       ((poly_add:(real)list->(real)list->(real)list) (y:(real)list)
       (z:(real)list)) =
       (poly_add:(real)list->(real)list->(real)list)
       ((poly_add:(real)list->(real)list->(real)list) (x:(real)list)
       (y:(real)list))
       (z:(real)list)) /\
  (!(x:(real)list).
       (poly_add:(real)list->(real)list->(real)list)
       ((neutral:((real)list->(real)list->(real)list)->(real)list)
       (poly_add:(real)list->(real)list->(real)list))
       (x:(real)list) =
       (x:(real)list)) [2]
    by exec_tactic "let lem1 = CONJ POLY_ADD_SYM (CONJ POLY_ADD_ASSOC POLY_ADD_NEUTRAL) in\nACCEPT_TAC lem1";
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [monoidal]),2;
|miz}));;

let POLY_DIFF_AUX_ADD_LEMMA = Miz3_inline.prove
 (`!t1 t2 n. poly_diff_aux n (t1 ++ t2) =
             (poly_diff_aux n t1) ++ (poly_diff_aux n t2)`,
  ("@binding:Library/poly.ml:1503:4:POLY_DIFF_AUX_ADD_LEMMA:0", {miz|!(t1:(real)list) (t2:(real)list) (n:num).
    (poly_diff_aux:num->(real)list->(real)list) (n:num)
    ((poly_add:(real)list->(real)list->(real)list) (t1:(real)list)
    (t2:(real)list)) =
    (poly_add:(real)list->(real)list->(real)list)
    ((poly_diff_aux:num->(real)list->(real)list) (n:num)
    (t1:(real)list))
    ((poly_diff_aux:num->(real)list->(real)list) (n:num)
    (t2:(real)list)) [1]
proof
  !(t2:(real)list) (n:num).
      (poly_diff_aux:num->(real)list->(real)list) (n:num)
      ((poly_add:(real)list->(real)list->(real)list) []
      (t2:(real)list)) =
      (poly_add:(real)list->(real)list->(real)list)
      ((poly_diff_aux:num->(real)list->(real)list) (n:num) [])
      ((poly_diff_aux:num->(real)list->(real)list) (n:num)
      (t2:(real)list)) [2] by SIMP_TAC [POLY_ADD_CLAUSES; poly_diff_aux];
  !(h:real) (t:(real)list).
      (!(t2:(real)list) (n:num).
           (poly_diff_aux:num->(real)list->(real)list) (n:num)
           ((poly_add:(real)list->(real)list->(real)list)
            (t:(real)list)
           (t2:(real)list)) =
           (poly_add:(real)list->(real)list->(real)list)
           ((poly_diff_aux:num->(real)list->(real)list) (n:num)
           (t:(real)list))
           ((poly_diff_aux:num->(real)list->(real)list) (n:num)
           (t2:(real)list)))
      ==> (!(t2:(real)list) (n:num).
               (poly_diff_aux:num->(real)list->(real)list) (n:num)
               ((poly_add:(real)list->(real)list->(real)list)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))
               (t2:(real)list)) =
               (poly_add:(real)list->(real)list->(real)list)
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               (t2:(real)list))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(t2:(real)list) (n:num).
               (poly_diff_aux:num->(real)list->(real)list) (n:num)
               ((poly_add:(real)list->(real)list->(real)list)
                (t:(real)list)
               (t2:(real)list)) =
               (poly_add:(real)list->(real)list->(real)list)
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               (t:(real)list))
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               (t2:(real)list)) [4];
    !(n:num).
        (poly_diff_aux:num->(real)list->(real)list) (n:num)
        ((poly_add:(real)list->(real)list->(real)list)
         ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        []) =
        (poly_add:(real)list->(real)list->(real)list)
        ((CONS:real->(real)list->(real)list)
         ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
         (h:real))
        ((poly_diff_aux:num->(real)list->(real)list)
         ((SUC:num->num) (n:num))
        (t:(real)list)))
        ((poly_diff_aux:num->(real)list->(real)list) (n:num) []) [5]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [POLY_ADD_CLAUSES; poly_diff_aux]),4;
    !(h':real) (t':(real)list).
        (!(n:num).
             (poly_diff_aux:num->(real)list->(real)list) (n:num)
             ((poly_add:(real)list->(real)list->(real)list)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list))
             (t':(real)list)) =
             (poly_add:(real)list->(real)list->(real)list)
             ((CONS:real->(real)list->(real)list)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)(n:num))
              (h:real))
             ((poly_diff_aux:num->(real)list->(real)list)
              ((SUC:num->num) (n:num))
             (t:(real)list)))
             ((poly_diff_aux:num->(real)list->(real)list) (n:num)
             (t':(real)list)))
        ==> (!(n:num).
                 (poly_diff_aux:num->(real)list->(real)list) (n:num)
                 ((poly_add:(real)list->(real)list->(real)list)
                  ((CONS:real->(real)list->(real)list) (h:real)
                  (t:(real)list))
                 ((CONS:real->(real)list->(real)list) (h':real)
                 (t':(real)list))) =
                 (poly_add:(real)list->(real)list->(real)list)
                 ((CONS:real->(real)list->(real)list)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(n:num))
                  (h:real))
                 ((poly_diff_aux:num->(real)list->(real)list)
                  ((SUC:num->num) (n:num))
                 (t:(real)list)))
                 ((poly_diff_aux:num->(real)list->(real)list) (n:num)
                 ((CONS:real->(real)list->(real)list) (h':real)
                 (t':(real)list)))) [6]
    proof
      let h' be real;
      let t' be (real)list;
      assume !(n:num).
                 (poly_diff_aux:num->(real)list->(real)list) (n:num)
                 ((poly_add:(real)list->(real)list->(real)list)
                  ((CONS:real->(real)list->(real)list) (h:real)
                  (t:(real)list))
                 (t':(real)list)) =
                 (poly_add:(real)list->(real)list->(real)list)
                 ((CONS:real->(real)list->(real)list)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(n:num))
                  (h:real))
                 ((poly_diff_aux:num->(real)list->(real)list)
                  ((SUC:num->num) (n:num))
                 (t:(real)list)))
                 ((poly_diff_aux:num->(real)list->(real)list) (n:num)
                 (t':(real)list)) [7];
      !(n:num).
          (CONS:real->(real)list->(real)list)
          ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_add:real->real->real) (h:real) (h':real)))
          ((poly_diff_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          ((poly_add:(real)list->(real)list->(real)list) (t:(real)list)
          (t':(real)list))) =
          (CONS:real->(real)list->(real)list)
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           (h:real))
          ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
          (h':real)))
          ((poly_add:(real)list->(real)list->(real)list)
           ((poly_diff_aux:num->(real)list->(real)list)
            ((SUC:num->num) (n:num))
           (t:(real)list))
          ((poly_diff_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t':(real)list))) [8]
      proof
        let n be num;
        (CONS:real->(real)list->(real)list)
        ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_add:real->real->real) (h:real) (h':real)))
        ((poly_diff_aux:num->(real)list->(real)list)
         ((SUC:num->num) (n:num))
        ((poly_add:(real)list->(real)list->(real)list) (t:(real)list)
        (t':(real)list))) =
        (CONS:real->(real)list->(real)list)
        ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_add:real->real->real) (h:real) (h':real)))
        ((poly_add:(real)list->(real)list->(real)list)
         ((poly_diff_aux:num->(real)list->(real)list)
          ((SUC:num->num) (n:num))
         (t:(real)list))
        ((poly_diff_aux:num->(real)list->(real)list)
         ((SUC:num->num) (n:num))
        (t':(real)list))) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC []),4,7;
        (CONS:real->(real)list->(real)list)
        ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_add:real->real->real) (h:real) (h':real)))
        ((poly_diff_aux:num->(real)list->(real)list)
         ((SUC:num->num) (n:num))
        ((poly_add:(real)list->(real)list->(real)list) (t:(real)list)
        (t':(real)list))) =
        (CONS:real->(real)list->(real)list)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
         (h:real))
        ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        (h':real)))
        ((poly_add:(real)list->(real)list->(real)list)
         ((poly_diff_aux:num->(real)list->(real)list)
          ((SUC:num->num) (n:num))
         (t:(real)list))
        ((poly_diff_aux:num->(real)list->(real)list)
         ((SUC:num->num) (n:num))
        (t':(real)list))) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lem =\n  REAL_ARITH (parse_term \"!n h h'. (&n * h) + (&n * h') = &n * (h + h')\") in\nONCE_REWRITE_TAC [lem]"),4,7,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [POLY_ADD_CLAUSES]),4,7,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [POLY_ADD_CLAUSES; poly_diff_aux]),4,7,8;
    !(t2:(real)list) (n:num).
        (poly_diff_aux:num->(real)list->(real)list) (n:num)
        ((poly_add:(real)list->(real)list->(real)list)
         ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        (t2:(real)list)) =
        (poly_add:(real)list->(real)list->(real)list)
        ((CONS:real->(real)list->(real)list)
         ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
         (h:real))
        ((poly_diff_aux:num->(real)list->(real)list)
         ((SUC:num->num) (n:num))
        (t:(real)list)))
        ((poly_diff_aux:num->(real)list->(real)list) (n:num)
        (t2:(real)list)) [11]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [POLY_ADD_CLAUSES; poly_diff_aux]),4,11;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let POLYDIFF_ADD = Miz3_inline.prove
 (`!p1 p2. (poly_diff (p1 ++ p2)) = (poly_diff p1  ++ poly_diff p2)`,
  ("@binding:Library/poly.ml:1516:4:POLYDIFF_ADD:0", {miz|!(p1:(real)list) (p2:(real)list).
    (poly_diff:(real)list->(real)list)
    ((poly_add:(real)list->(real)list->(real)list) (p1:(real)list)
    (p2:(real)list)) =
    (poly_add:(real)list->(real)list->(real)list)
    ((poly_diff:(real)list->(real)list) (p1:(real)list))
    ((poly_diff:(real)list->(real)list) (p2:(real)list)) [1]
proof
  (poly_diff:(real)list->(real)list)
  ((poly_add:(real)list->(real)list->(real)list) [] []) =
  (poly_add:(real)list->(real)list->(real)list)
  ((poly_diff:(real)list->(real)list) [])
  ((poly_diff:(real)list->(real)list) []) [2]
    by SIMP_TAC [poly_add; poly_diff];
  !(h:real) (t:(real)list).
      (poly_diff:(real)list->(real)list)
      ((poly_add:(real)list->(real)list->(real)list) [] (t:(real)list)) =
      (poly_add:(real)list->(real)list->(real)list)
      ((poly_diff:(real)list->(real)list) [])
      ((poly_diff:(real)list->(real)list) (t:(real)list))
      ==> (poly_diff:(real)list->(real)list)
          ((poly_add:(real)list->(real)list->(real)list) []
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
          (poly_add:(real)list->(real)list->(real)list)
          ((poly_diff:(real)list->(real)list) [])
          ((poly_diff:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume (poly_diff:(real)list->(real)list)
           ((poly_add:(real)list->(real)list->(real)list) []
           (t:(real)list)) =
           (poly_add:(real)list->(real)list->(real)list)
           ((poly_diff:(real)list->(real)list) [])
           ((poly_diff:(real)list->(real)list) (t:(real)list)) [4];
  qed by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [poly_add; poly_diff]),4;
  !(h:real) (t:(real)list).
      (!(p2:(real)list).
           (poly_diff:(real)list->(real)list)
           ((poly_add:(real)list->(real)list->(real)list)
            (t:(real)list)
           (p2:(real)list)) =
           (poly_add:(real)list->(real)list->(real)list)
           ((poly_diff:(real)list->(real)list) (t:(real)list))
           ((poly_diff:(real)list->(real)list) (p2:(real)list)))
      ==> (poly_diff:(real)list->(real)list)
          ((poly_add:(real)list->(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list))
          []) =
          (poly_add:(real)list->(real)list->(real)list)
          ((poly_diff:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
          ((poly_diff:(real)list->(real)list) []) [5]
  proof
    let h be real;
    let t be (real)list;
    assume !(p2:(real)list).
               (poly_diff:(real)list->(real)list)
               ((poly_add:(real)list->(real)list->(real)list)
                (t:(real)list)
               (p2:(real)list)) =
               (poly_add:(real)list->(real)list->(real)list)
               ((poly_diff:(real)list->(real)list) (t:(real)list))
               ((poly_diff:(real)list->(real)list) (p2:(real)list)) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [poly_add; poly_diff; POLY_ADD_CLAUSES]),6;
  !(h:real) (h':real) (t:(real)list) (t':(real)list).
      (poly_diff:(real)list->(real)list)
      ((poly_add:(real)list->(real)list->(real)list)
       ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
      (t':(real)list)) =
      (poly_add:(real)list->(real)list->(real)list)
      ((poly_diff:(real)list->(real)list)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
      ((poly_diff:(real)list->(real)list) (t':(real)list))
      ==> (!(p2:(real)list).
               (poly_diff:(real)list->(real)list)
               ((poly_add:(real)list->(real)list->(real)list)
                (t:(real)list)
               (p2:(real)list)) =
               (poly_add:(real)list->(real)list->(real)list)
               ((poly_diff:(real)list->(real)list) (t:(real)list))
               ((poly_diff:(real)list->(real)list) (p2:(real)list)))
      ==> (poly_diff:(real)list->(real)list)
          ((poly_add:(real)list->(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list))
          ((CONS:real->(real)list->(real)list) (h':real)
          (t':(real)list))) =
          (poly_add:(real)list->(real)list->(real)list)
          ((poly_diff:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
          ((poly_diff:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h':real)
          (t':(real)list))) [7]
  proof
    let h h' be real;
    let t t' be (real)list;
    assume (poly_diff:(real)list->(real)list)
           ((poly_add:(real)list->(real)list->(real)list)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list))
           (t':(real)list)) =
           (poly_add:(real)list->(real)list->(real)list)
           ((poly_diff:(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)))
           ((poly_diff:(real)list->(real)list) (t':(real)list)) [8];
    assume !(p2:(real)list).
               (poly_diff:(real)list->(real)list)
               ((poly_add:(real)list->(real)list->(real)list)
                (t:(real)list)
               (p2:(real)list)) =
               (poly_add:(real)list->(real)list->(real)list)
               ((poly_diff:(real)list->(real)list) (t:(real)list))
               ((poly_diff:(real)list->(real)list) (p2:(real)list)) [9];
    (if (F:bool)
     then []
     else (poly_diff_aux:num->(real)list->(real)list) 1
          ((TL:(real)list->(real)list)
          ((poly_add:(real)list->(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list))
          ((CONS:real->(real)list->(real)list) (h':real)
          (t':(real)list))))) =
    (poly_add:(real)list->(real)list->(real)list)
    (if (F:bool)
     then []
     else (poly_diff_aux:num->(real)list->(real)list) 1
          ((TL:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))))
    (if (F:bool)
     then []
     else (poly_diff_aux:num->(real)list->(real)list) 1
          ((TL:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h':real)
          (t':(real)list)))) [10]
      by MIZ3_HOL_CONTEXT [""; ""] (exec_tactic "let lem2 =\n  prove\n    ((parse_term\n        \"!h0 t0 h1 t1.\\n          (TL ((CONS h0 t0) ++ (CONS h1 t1))\\n        = (TL (CONS h0 t0)) ++ (TL (CONS h1 t1)))\"),\n      (then_\n         (then_\n            (then_ (then_ (REPEAT STRIP_TAC) (REWRITE_TAC [poly_add]))\n               (ONCE_REWRITE_TAC [NOT_CONS_NIL])) (REWRITE_TAC [TL]))\n         (SIMP_TAC []))) in\nSIMP_TAC [lem2; POLY_DIFF_AUX_ADD_LEMMA]"),9,8;
    (if (poly_add:(real)list->(real)list->(real)list)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        ((CONS:real->(real)list->(real)list) (h':real) (t':(real)list)) =
        []
     then []
     else (poly_diff_aux:num->(real)list->(real)list) 1
          ((TL:(real)list->(real)list)
          ((poly_add:(real)list->(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list))
          ((CONS:real->(real)list->(real)list) (h':real)
          (t':(real)list))))) =
    (poly_add:(real)list->(real)list->(real)list)
    (if (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
        []
     then []
     else (poly_diff_aux:num->(real)list->(real)list) 1
          ((TL:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))))
    (if (CONS:real->(real)list->(real)list) (h':real) (t':(real)list) =
        []
     then []
     else (poly_diff_aux:num->(real)list->(real)list) 1
          ((TL:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h':real)
          (t':(real)list)))) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lem1 =\n  prove\n    ((parse_term \"!h0 t0 h1 t1. ~(((CONS h0 t0) ++ (CONS h1 t1)) = [])\"),\n      (SIMP_TAC [POLY_ADD_CLAUSES; NOT_CONS_NIL])) in\nONCE_REWRITE_TAC [lem1; NOT_CONS_NIL]"),9,8,10;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [poly_diff]),9,8,11;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT LIST_INDUCT_TAC),2,3,5,7;
|miz}));;

let POLY_DIFF_AUX_POLY_CMUL =  Miz3_inline.prove
 (`!p c n. poly_diff_aux n (c ## p) = c ## (poly_diff_aux n p)`,
  ("@binding:Library/poly.ml:1537:4:POLY_DIFF_AUX_POLY_CMUL:0", {miz|!(p:(real)list) (c:real) (n:num).
    (poly_diff_aux:num->(real)list->(real)list) (n:num)
    ((poly_cmul:real->(real)list->(real)list) (c:real) (p:(real)list)) =
    (poly_cmul:real->(real)list->(real)list) (c:real)
    ((poly_diff_aux:num->(real)list->(real)list) (n:num)
    (p:(real)list)) [1]
proof
  !(c:real) (n:num).
      (poly_diff_aux:num->(real)list->(real)list) (n:num)
      ((poly_cmul:real->(real)list->(real)list) (c:real) []) =
      (poly_cmul:real->(real)list->(real)list) (c:real)
      ((poly_diff_aux:num->(real)list->(real)list) (n:num) []) [2]
  proof
    let c be real;
    !(n:num).
        (poly_diff_aux:num->(real)list->(real)list) (n:num)
        ((poly_cmul:real->(real)list->(real)list) (c:real) []) =
        (poly_cmul:real->(real)list->(real)list) (c:real)
        ((poly_diff_aux:num->(real)list->(real)list) (n:num) []) [3]
    proof
      let n be num;
    qed
      by exec_tactic "let lem01 =\n  ASSUME\n    (parse_term \"!c n. poly_diff_aux n (c ## t) = c ## poly_diff_aux n t\") in\nlet lem02 = SPECL [parse_term \"c:real\"; parse_term \"SUC n\"] lem01 in\nSIMP_TAC\n  [poly_cmul;\n  poly_diff_aux;\n  lem02;\n  REAL_ARITH (parse_term \"(a:real) * b * c = b * a * c\")]";
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(h:real) (t:(real)list).
      (!(c:real) (n:num).
           (poly_diff_aux:num->(real)list->(real)list) (n:num)
           ((poly_cmul:real->(real)list->(real)list) (c:real)
           (t:(real)list)) =
           (poly_cmul:real->(real)list->(real)list) (c:real)
           ((poly_diff_aux:num->(real)list->(real)list) (n:num)
           (t:(real)list)))
      ==> (!(c:real) (n:num).
               (poly_diff_aux:num->(real)list->(real)list) (n:num)
               ((poly_cmul:real->(real)list->(real)list) (c:real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))) =
               (poly_cmul:real->(real)list->(real)list) (c:real)
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))) [4]
  proof
    let h be real;
    let t be (real)list;
    assume !(c:real) (n:num).
               (poly_diff_aux:num->(real)list->(real)list) (n:num)
               ((poly_cmul:real->(real)list->(real)list) (c:real)
               (t:(real)list)) =
               (poly_cmul:real->(real)list->(real)list) (c:real)
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               (t:(real)list)) [5];
    !(c:real) (n:num).
        (poly_diff_aux:num->(real)list->(real)list) (n:num)
        ((poly_cmul:real->(real)list->(real)list) (c:real)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
        (poly_cmul:real->(real)list->(real)list) (c:real)
        ((poly_diff_aux:num->(real)list->(real)list) (n:num)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) [6]
    proof
      let c be real;
      !(n:num).
          (poly_diff_aux:num->(real)list->(real)list) (n:num)
          ((poly_cmul:real->(real)list->(real)list) (c:real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
          (poly_cmul:real->(real)list->(real)list) (c:real)
          ((poly_diff_aux:num->(real)list->(real)list) (n:num)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) [7]
      proof
        let n be num;
      qed
        by MIZ3_HOL_CONTEXT [""] (exec_tactic "let lem01 =\n  ASSUME\n    (parse_term \"!c n. poly_diff_aux n (c ## t) = c ## poly_diff_aux n t\") in\nlet lem02 = SPECL [parse_term \"c:real\"; parse_term \"SUC n\"] lem01 in\nSIMP_TAC\n  [poly_cmul;\n  poly_diff_aux;\n  lem02;\n  REAL_ARITH (parse_term \"(a:real) * b * c = b * a * c\")]"),5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),5,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,4;
|miz}));;

let POLY_CMUL_POLY_DIFF = Miz3_inline.prove
 (`!p c. poly_diff (c ## p) = c ## (poly_diff p)`,
  ("@binding:Library/poly.ml:1546:4:POLY_CMUL_POLY_DIFF:0", {miz|!(p:(real)list) (c:real).
    (poly_diff:(real)list->(real)list)
    ((poly_cmul:real->(real)list->(real)list) (c:real) (p:(real)list)) =
    (poly_cmul:real->(real)list->(real)list) (c:real)
    ((poly_diff:(real)list->(real)list) (p:(real)list)) [1]
proof
  !(c:real).
      (poly_diff:(real)list->(real)list)
      ((poly_cmul:real->(real)list->(real)list) (c:real) []) =
      (poly_cmul:real->(real)list->(real)list) (c:real)
      ((poly_diff:(real)list->(real)list) []) [2]
    by SIMP_TAC
  [poly_diff; POLY_DIFF_AUX_POLY_CMUL; TL_POLY_CMUL; poly_cmul; NOT_CONS_NIL];
  !(h:real) (t:(real)list).
      (!(c:real).
           (poly_diff:(real)list->(real)list)
           ((poly_cmul:real->(real)list->(real)list) (c:real)
           (t:(real)list)) =
           (poly_cmul:real->(real)list->(real)list) (c:real)
           ((poly_diff:(real)list->(real)list) (t:(real)list)))
      ==> (!(c:real).
               (poly_diff:(real)list->(real)list)
               ((poly_cmul:real->(real)list->(real)list) (c:real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))) =
               (poly_cmul:real->(real)list->(real)list) (c:real)
               ((poly_diff:(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(c:real).
               (poly_diff:(real)list->(real)list)
               ((poly_cmul:real->(real)list->(real)list) (c:real)
               (t:(real)list)) =
               (poly_cmul:real->(real)list->(real)list) (c:real)
               ((poly_diff:(real)list->(real)list) (t:(real)list)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (SIMP_TAC
  [poly_diff; POLY_DIFF_AUX_POLY_CMUL; TL_POLY_CMUL; poly_cmul; NOT_CONS_NIL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Theorems about the lengths of lists from the polynomial operations.       *)
(* ------------------------------------------------------------------------- *)

let POLY_CMUL_LENGTH = Miz3_inline.prove
 (`!c p. LENGTH (c ## p) =  LENGTH p`,
  ("@binding:Library/poly.ml:1556:4:POLY_CMUL_LENGTH:0", {miz|!(c:real) (p:(real)list).
    (LENGTH:(real)list->num)
    ((poly_cmul:real->(real)list->(real)list) (c:real) (p:(real)list)) =
    (LENGTH:(real)list->num) (p:(real)list) [1]
proof
  let c be real;
  (LENGTH:(real)list->num)
  ((poly_cmul:real->(real)list->(real)list) (c:real) []) =
  (LENGTH:(real)list->num) [] [2] by SIMP_TAC [poly_cmul];
  !(h:real) (t:(real)list).
      (LENGTH:(real)list->num)
      ((poly_cmul:real->(real)list->(real)list) (c:real)
      (t:(real)list)) =
      (LENGTH:(real)list->num) (t:(real)list)
      ==> (LENGTH:(real)list->num)
          ((poly_cmul:real->(real)list->(real)list) (c:real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
          (LENGTH:(real)list->num)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) [3]
  proof
    let h be real;
    let t be (real)list;
    assume (LENGTH:(real)list->num)
           ((poly_cmul:real->(real)list->(real)list) (c:real)
           (t:(real)list)) =
           (LENGTH:(real)list->num) (t:(real)list) [4];
    (LENGTH:(real)list->num)
    ((CONS:real->(real)list->(real)list)
     ((real_mul:real->real->real) (c:real) (h:real))
    ((poly_cmul:real->(real)list->(real)list) (c:real) (t:(real)list))) =
    (LENGTH:(real)list->num)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LENGTH]),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [poly_cmul]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let POLY_ADD_LENGTH = Miz3_inline.prove
 (`!p q. LENGTH (p ++ q) =  MAX (LENGTH p) (LENGTH q)`,
  ("@binding:Library/poly.ml:1563:4:POLY_ADD_LENGTH:0", {miz|!(p:(real)list) (q:(real)list).
    (LENGTH:(real)list->num)
    ((poly_add:(real)list->(real)list->(real)list) (p:(real)list)
    (q:(real)list)) =
    (MAX:num->num->num) ((LENGTH:(real)list->num) (p:(real)list))
    ((LENGTH:(real)list->num) (q:(real)list)) [1]
proof
  !(q:(real)list).
      (LENGTH:(real)list->num) (q:(real)list) =
      (MAX:num->num->num) 0 ((LENGTH:(real)list->num) (q:(real)list)) [2]
    by ARITH_TAC;
  !(q:(real)list).
      (LENGTH:(real)list->num)
      ((poly_add:(real)list->(real)list->(real)list) [] (q:(real)list)) =
      (MAX:num->num->num) ((LENGTH:(real)list->num) [])
      ((LENGTH:(real)list->num) (q:(real)list)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [poly_add; LENGTH]),2;
  !(h:real) (t:(real)list).
      (!(q:(real)list).
           (LENGTH:(real)list->num)
           ((poly_add:(real)list->(real)list->(real)list)
            (t:(real)list)
           (q:(real)list)) =
           (MAX:num->num->num)
           ((LENGTH:(real)list->num) (t:(real)list))
           ((LENGTH:(real)list->num) (q:(real)list)))
      ==> (!(q:(real)list).
               (LENGTH:(real)list->num)
               ((poly_add:(real)list->(real)list->(real)list)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))
               (q:(real)list)) =
               (MAX:num->num->num)
               ((LENGTH:(real)list->num)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))
               ((LENGTH:(real)list->num) (q:(real)list))) [4]
  proof
    let h be real;
    let t be (real)list;
    assume !(q:(real)list).
               (LENGTH:(real)list->num)
               ((poly_add:(real)list->(real)list->(real)list)
                (t:(real)list)
               (q:(real)list)) =
               (MAX:num->num->num)
               ((LENGTH:(real)list->num) (t:(real)list))
               ((LENGTH:(real)list->num) (q:(real)list)) [5];
    (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) =
    (MAX:num->num->num)
    ((SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)))
    0 [6] by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),5;
    (LENGTH:(real)list->num)
    ((poly_add:(real)list->(real)list->(real)list)
     ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
    []) =
    (MAX:num->num->num)
    ((LENGTH:(real)list->num)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
    ((LENGTH:(real)list->num) []) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [poly_add; LENGTH]),5,6;
    !(h':real) (t':(real)list).
        (LENGTH:(real)list->num)
        ((poly_add:(real)list->(real)list->(real)list)
         ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        (t':(real)list)) =
        (MAX:num->num->num)
        ((LENGTH:(real)list->num)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
        ((LENGTH:(real)list->num) (t':(real)list))
        ==> (LENGTH:(real)list->num)
            ((poly_add:(real)list->(real)list->(real)list)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))
            ((CONS:real->(real)list->(real)list) (h':real)
            (t':(real)list))) =
            (MAX:num->num->num)
            ((LENGTH:(real)list->num)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)))
            ((LENGTH:(real)list->num)
            ((CONS:real->(real)list->(real)list) (h':real)
            (t':(real)list))) [8]
    proof
      let h' be real;
      let t' be (real)list;
      assume (LENGTH:(real)list->num)
             ((poly_add:(real)list->(real)list->(real)list)
             ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
             (t':(real)list)) =
             (MAX:num->num->num)
             ((LENGTH:(real)list->num)
             ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
             ((LENGTH:(real)list->num) (t':(real)list)) [9];
      (LENGTH:(real)list->num) (t:(real)list) >
      (LENGTH:(real)list->num) (t':(real)list)
      ==> (SUC:num->num)
          (if (LENGTH:(real)list->num) (t:(real)list) >
              (LENGTH:(real)list->num) (t':(real)list)
           then (LENGTH:(real)list->num) (t:(real)list)
           else (LENGTH:(real)list->num) (t':(real)list)) =
          (if (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) >
              (SUC:num->num) ((LENGTH:(real)list->num) (t':(real)list))
           then (SUC:num->num)
                ((LENGTH:(real)list->num) (t:(real)list))
           else (SUC:num->num)
                ((LENGTH:(real)list->num) (t':(real)list))) [10]
      proof
        assume (LENGTH:(real)list->num) (t:(real)list) >
               (LENGTH:(real)list->num) (t':(real)list) [11];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "x > y ==> (SUC x) > (SUC y)")]),5,9,11;
      ~((LENGTH:(real)list->num) (t:(real)list) >
        (LENGTH:(real)list->num) (t':(real)list))
      ==> (SUC:num->num)
          (if (LENGTH:(real)list->num) (t:(real)list) >
              (LENGTH:(real)list->num) (t':(real)list)
           then (LENGTH:(real)list->num) (t:(real)list)
           else (LENGTH:(real)list->num) (t':(real)list)) =
          (if (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) >
              (SUC:num->num) ((LENGTH:(real)list->num) (t':(real)list))
           then (SUC:num->num)
                ((LENGTH:(real)list->num) (t:(real)list))
           else (SUC:num->num)
                ((LENGTH:(real)list->num) (t':(real)list))) [12]
      proof
        assume ~((LENGTH:(real)list->num) (t:(real)list) >
                 (LENGTH:(real)list->num) (t':(real)list)) [13];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(x > y) ==> ~((SUC x) > (SUC y))")]),5,9,13;
      (SUC:num->num)
      (if (LENGTH:(real)list->num) (t:(real)list) >
          (LENGTH:(real)list->num) (t':(real)list)
       then (LENGTH:(real)list->num) (t:(real)list)
       else (LENGTH:(real)list->num) (t':(real)list)) =
      (if (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) >
          (SUC:num->num) ((LENGTH:(real)list->num) (t':(real)list))
       then (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list))
       else (SUC:num->num) ((LENGTH:(real)list->num) (t':(real)list))) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "LENGTH (t:(real)list) > LENGTH (t':(real)list)")),5,9,10,12;
      (SUC:num->num)
      ((MAX:num->num->num) ((LENGTH:(real)list->num) (t:(real)list))
      ((LENGTH:(real)list->num) (t':(real)list))) =
      (MAX:num->num->num)
      ((SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)))
      ((SUC:num->num) ((LENGTH:(real)list->num) (t':(real)list))) [15] by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC
  [ARITH_RULE (parse_term "MAX x y = if (x > y) then x else y")]),5,9,14;
      (SUC:num->num)
      ((LENGTH:(real)list->num)
      ((poly_add:(real)list->(real)list->(real)list) (t:(real)list)
      (t':(real)list))) =
      (MAX:num->num->num)
      ((SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)))
      ((SUC:num->num) ((LENGTH:(real)list->num) (t':(real)list))) [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC []),5,9,15;
      (LENGTH:(real)list->num)
      (if (F:bool)
       then (CONS:real->(real)list->(real)list) (h:real) (t:(real)list)
       else (CONS:real->(real)list->(real)list)
            ((real_add:real->real->real) (h:real)
            ((HD:(real)list->real)
            ((CONS:real->(real)list->(real)list) (h':real)
            (t':(real)list))))
            ((poly_add:(real)list->(real)list->(real)list)
             (t:(real)list)
            ((TL:(real)list->(real)list)
            ((CONS:real->(real)list->(real)list) (h':real)
            (t':(real)list))))) =
      (MAX:num->num->num)
      ((SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)))
      ((SUC:num->num) ((LENGTH:(real)list->num) (t':(real)list))) [17]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [HD; TL; LENGTH]),5,9,16;
      (LENGTH:(real)list->num)
      (if (CONS:real->(real)list->(real)list) (h':real) (t':(real)list) =
          []
       then (CONS:real->(real)list->(real)list) (h:real) (t:(real)list)
       else (CONS:real->(real)list->(real)list)
            ((real_add:real->real->real) (h:real)
            ((HD:(real)list->real)
            ((CONS:real->(real)list->(real)list) (h':real)
            (t':(real)list))))
            ((poly_add:(real)list->(real)list->(real)list)
             (t:(real)list)
            ((TL:(real)list->(real)list)
            ((CONS:real->(real)list->(real)list) (h':real)
            (t':(real)list))))) =
      (MAX:num->num->num)
      ((SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)))
      ((SUC:num->num) ((LENGTH:(real)list->num) (t':(real)list))) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [NOT_CONS_NIL]),5,9,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [poly_add; LENGTH]),5,9,18;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),5,7,8;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
|miz}));;

let POLY_MUL_LENGTH = Miz3_inline.prove
 (`!p h t. LENGTH (p ** (CONS h t)) >= LENGTH p`,
  ("@binding:Library/poly.ml:1579:4:POLY_MUL_LENGTH:0", {miz|!(p:(real)list) (h:real) (t:(real)list).
    (LENGTH:(real)list->num)
    ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) >=
    (LENGTH:(real)list->num) (p:(real)list) [1]
proof
  (LENGTH:(real)list->num) [] >= (LENGTH:(real)list->num) [] [2]
    by ARITH_TAC;
  !(h:real) (t:(real)list).
      (LENGTH:(real)list->num)
      ((poly_mul:(real)list->(real)list->(real)list) []
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) >=
      (LENGTH:(real)list->num) [] [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [POLY_MUL_CLAUSES]),2;
  !(h:real) (t:(real)list).
      (!(h:real) (t':(real)list).
           (LENGTH:(real)list->num)
           ((poly_mul:(real)list->(real)list->(real)list)
            (t:(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t':(real)list))) >=
           (LENGTH:(real)list->num) (t:(real)list))
      ==> (!(h':real) (t':(real)list).
               (LENGTH:(real)list->num)
               ((poly_mul:(real)list->(real)list->(real)list)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))
               ((CONS:real->(real)list->(real)list) (h':real)
               (t':(real)list))) >=
               (LENGTH:(real)list->num)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))) [4]
  proof
    let h be real;
    let t be (real)list;
    assume !(h:real) (t':(real)list).
               (LENGTH:(real)list->num)
               ((poly_mul:(real)list->(real)list->(real)list)
                (t:(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t':(real)list))) >=
               (LENGTH:(real)list->num) (t:(real)list) [5];
    (t:(real)list) = []
    ==> (!(h':real) (t':(real)list).
             (LENGTH:(real)list->num)
             (if (t:(real)list) = []
              then (poly_cmul:real->(real)list->(real)list) (h:real)
                   ((CONS:real->(real)list->(real)list) (h':real)
                   (t':(real)list))
              else (poly_add:(real)list->(real)list->(real)list)
                   ((poly_cmul:real->(real)list->(real)list) (h:real)
                   ((CONS:real->(real)list->(real)list) (h':real)
                   (t':(real)list)))
                   ((CONS:real->(real)list->(real)list)
                    ((real_of_num:num->real)0)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    (t:(real)list)
                   ((CONS:real->(real)list->(real)list) (h':real)
                   (t':(real)list))))) >=
             (LENGTH:(real)list->num)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))) [6]
    proof
      assume (t:(real)list) = [] [7];
      !(t':(real)list).
          (SUC:num->num) ((LENGTH:(real)list->num) (t':(real)list)) >=
          (SUC:num->num) 0 [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),5,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [POLY_CMUL_LENGTH; LENGTH]),5,7,8;
    ~((t:(real)list) = [])
    ==> (!(h':real) (t':(real)list).
             (LENGTH:(real)list->num)
             (if (t:(real)list) = []
              then (poly_cmul:real->(real)list->(real)list) (h:real)
                   ((CONS:real->(real)list->(real)list) (h':real)
                   (t':(real)list))
              else (poly_add:(real)list->(real)list->(real)list)
                   ((poly_cmul:real->(real)list->(real)list) (h:real)
                   ((CONS:real->(real)list->(real)list) (h':real)
                   (t':(real)list)))
                   ((CONS:real->(real)list->(real)list)
                    ((real_of_num:num->real)0)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    (t:(real)list)
                   ((CONS:real->(real)list->(real)list) (h':real)
                   (t':(real)list))))) >=
             (LENGTH:(real)list->num)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))) [9]
    proof
      assume ~((t:(real)list) = []) [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (exec_tactic "let lemma01 =\n  ASSUME (parse_term \"!h t'. LENGTH (t ** CONS h t') >= LENGTH t\") in\nlet lemma02 =\n  SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"] lemma01 in\nlet lemma03 =\n  ONCE_REWRITE_RULE\n    [ARITH_RULE (parse_term \"(x:num) >= y <=> SUC x >= SUC y\")] lemma02 in\nlet lemma05 = ARITH_RULE (parse_term \"(y:num) >= z ==> (x + (y - x) >= z) \") in\nlet lemma06 =\n  SPECL\n    [parse_term \"SUC (LENGTH (t ** (CONS (h':real) t')))\";\n    parse_term \"LENGTH (h ## (CONS h' t'))\";\n    parse_term \"SUC (LENGTH (t:(real)list))\"] (GEN_ALL lemma05) in\nlet lemma07 = MATCH_MP lemma06 lemma03 in\nASM_SIMP_TAC\n  [POLY_ADD_LENGTH;\n  LENGTH;\n  lemma07;\n  ARITH_RULE (parse_term \"!x y. (MAX x y) = x + (y - x)\")]"),5,10;
    !(h':real) (t':(real)list).
        (LENGTH:(real)list->num)
        (if (t:(real)list) = []
         then (poly_cmul:real->(real)list->(real)list) (h:real)
              ((CONS:real->(real)list->(real)list) (h':real)
              (t':(real)list))
         else (poly_add:(real)list->(real)list->(real)list)
              ((poly_cmul:real->(real)list->(real)list) (h:real)
              ((CONS:real->(real)list->(real)list) (h':real)
              (t':(real)list)))
              ((CONS:real->(real)list->(real)list)
               ((real_of_num:num->real)0)
              ((poly_mul:(real)list->(real)list->(real)list)
               (t:(real)list)
              ((CONS:real->(real)list->(real)list) (h':real)
              (t':(real)list))))) >=
        (LENGTH:(real)list->num)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) [11]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(t:(real)list) = []")),5,6,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [poly_mul]),5,11;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
|miz}));;

let POLY_EXP_X_REC = Miz3_inline.prove
 (`!n. poly_exp [&0;&1] (SUC n) = CONS (&0) (poly_exp [&0;&1] n)`,
  ("@binding:Library/poly.ml:1599:4:POLY_EXP_X_REC:0", {miz|!(n:num).
    (poly_exp:(real)list->num->(real)list)
    [(real_of_num:num->real)0; (real_of_num:num->real)1]
    ((SUC:num->num) (n:num)) =
    (CONS:real->(real)list->(real)list) ((real_of_num:num->real)0)
    ((poly_exp:(real)list->num->(real)list)
     [(real_of_num:num->real)0; (real_of_num:num->real)1]
    (n:num)) [1] by exec_tactic "let lem01 =\n  MATCH_MP CONS_HD_TL (SPEC (parse_term \"(SUC n)\") NOT_POLY_EXP_X_NIL) in\nlet lem02 = ONCE_REWRITE_RULE [HD_POLY_EXP_X_SUC; TL_POLY_EXP_X_SUC] lem01 in\nACCEPT_TAC (GEN_ALL lem02)";
|miz}));;

let POLY_MUL_LENGTH2 = Miz3_inline.prove
 (`!q p. ~(q = []) ==> LENGTH (p ** q) >= LENGTH p`,
   ("@binding:Library/poly.ml:1605:4:POLY_MUL_LENGTH2:0", {miz|!(q:(real)list) (p:(real)list).
    ~((q:(real)list) = [])
    ==> (LENGTH:(real)list->num)
        ((poly_mul:(real)list->(real)list->(real)list) (p:(real)list)
        (q:(real)list)) >=
        (LENGTH:(real)list->num) (p:(real)list) [1]
proof
  (((!) :((real)list->bool)->bool)
   (\(p :(real)list).
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
        (NIL :(real)list))))
     ((((>=) :num->num->bool)
       ((LENGTH :(real)list->num)
        (((poly_mul :(real)list->(real)list->(real)list)
          (p :(real)list)) (NIL :(real)list))))
      ((LENGTH :(real)list->num) (p :(real)list)))))) [2]
    by SIMP_TAC [NOT_CONS_NIL; POLY_MUL_LENGTH];
  !(h:real) (t:(real)list).
      (!(p:(real)list).
           ~((t:(real)list) = [])
           ==> (LENGTH:(real)list->num)
               ((poly_mul:(real)list->(real)list->(real)list)
                (p:(real)list)
               (t:(real)list)) >=
               (LENGTH:(real)list->num) (p:(real)list))
      ==> (!(p:(real)list).
               ~((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list) =
                 [])
               ==> (LENGTH:(real)list->num)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    (p:(real)list)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list))) >=
                   (LENGTH:(real)list->num) (p:(real)list)) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(p:(real)list).
               ~((t:(real)list) = [])
               ==> (LENGTH:(real)list->num)
                   ((poly_mul:(real)list->(real)list->(real)list)
                    (p:(real)list)
                   (t:(real)list)) >=
                   (LENGTH:(real)list->num) (p:(real)list) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [NOT_CONS_NIL; POLY_MUL_LENGTH]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let POLY_EXP_X_LENGTH = Miz3_inline.prove
 (`!n. LENGTH (poly_exp [&0;&1] n) = SUC n`,
  ("@binding:Library/poly.ml:1609:4:POLY_EXP_X_LENGTH:0", {miz|!(n:num).
    (LENGTH:(real)list->num)
    ((poly_exp:(real)list->num->(real)list)
     [(real_of_num:num->real)0; (real_of_num:num->real)1]
    (n:num)) =
    (SUC:num->num) (n:num) [1]
proof
  (LENGTH:(real)list->num)
  ((poly_exp:(real)list->num->(real)list)
   [(real_of_num:num->real)0; (real_of_num:num->real)1]
  0) =
  (SUC:num->num) 0 [2] by ASM_SIMP_TAC
  [poly_exp;
  LENGTH;
  POLY_EXP_X_REC;
  ARITH_RULE (parse_term "(SUC x) = (SUC y) <=> x = y")];
  !(n:num).
      (LENGTH:(real)list->num)
      ((poly_exp:(real)list->num->(real)list)
       [(real_of_num:num->real)0; (real_of_num:num->real)1]
      (n:num)) =
      (SUC:num->num) (n:num)
      ==> (LENGTH:(real)list->num)
          ((poly_exp:(real)list->num->(real)list)
           [(real_of_num:num->real)0; (real_of_num:num->real)1]
          ((SUC:num->num) (n:num))) =
          (SUC:num->num) ((SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume (LENGTH:(real)list->num)
           ((poly_exp:(real)list->num->(real)list)
            [(real_of_num:num->real)0; (real_of_num:num->real)1]
           (n:num)) =
           (SUC:num->num) (n:num) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [poly_exp;
  LENGTH;
  POLY_EXP_X_REC;
  ARITH_RULE (parse_term "(SUC x) = (SUC y) <=> x = y")]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Expansion of a polynomial as a power sum.                                 *)
(* ------------------------------------------------------------------------- *)

let POLY_SUM_EQUIV = Miz3_inline.prove
 (`!p x.
     ~(p = []) ==>
     poly p x = sum (0..(PRE (LENGTH p))) (\i. (EL i p)*(x pow i))`,
  ("@binding:Library/poly.ml:1619:4:POLY_SUM_EQUIV:0", {miz|!(p:(real)list) (x:real).
    ~((p:(real)list) = [])
    ==> (poly:(real)list->real->real) (p:(real)list) (x:real) =
        (sum:(num->bool)->(num->real)->real)
        (0..(PRE:num->num) ((LENGTH:(real)list->num) (p:(real)list)))
        (\(i:num).
             (real_mul:real->real->real)
             ((EL:num->(real)list->real) (i:num) (p:(real)list))
             ((real_pow:real->num->real) (x:real) (i:num))) [1]
proof
  (((!) :(real->bool)->bool)
   (\(x :real).
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
        (NIL :(real)list))))
     ((((=) :real->real->bool)
       (((poly :(real)list->real->real) (NIL :(real)list)) (x :real)))
      (((sum :(num->bool)->(num->real)->real)
        ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
         ((PRE :num->num)
          ((LENGTH :(real)list->num) (NIL :(real)list)))))
       (\(i :num).
        (((real_mul :real->real->real)
          (((EL :num->(real)list->real) (i :num)) (NIL :(real)list)))
         (((real_pow :real->num->real) (x :real)) (i :num))))))))) [2]
    by SIMP_TAC [NOT_CONS_NIL];
  !(h:real) (t:(real)list).
      (!(x:real).
           ~((t:(real)list) = [])
           ==> (poly:(real)list->real->real) (t:(real)list) (x:real) =
               (sum:(num->bool)->(num->real)->real)
               (0..
                (PRE:num->num)
                ((LENGTH:(real)list->num) (t:(real)list)))
               (\(i:num).
                    (real_mul:real->real->real)
                    ((EL:num->(real)list->real) (i:num) (t:(real)list))
                    ((real_pow:real->num->real) (x:real) (i:num))))
      ==> (!(x:real).
               ~((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list) =
                 [])
               ==> (poly:(real)list->real->real)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list))
                   (x:real) =
                   (sum:(num->bool)->(num->real)->real)
                   (0..
                    (PRE:num->num)
                    ((LENGTH:(real)list->num)
                    ((CONS:real->(real)list->(real)list) (h:real)
                    (t:(real)list))))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((EL:num->(real)list->real) (i:num)
                        ((CONS:real->(real)list->(real)list) (h:real)
                        (t:(real)list)))
                        ((real_pow:real->num->real) (x:real) (i:num)))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(x:real).
               ~((t:(real)list) = [])
               ==> (poly:(real)list->real->real) (t:(real)list)
                   (x:real) =
                   (sum:(num->bool)->(num->real)->real)
                   (0..
                    (PRE:num->num)
                    ((LENGTH:(real)list->num) (t:(real)list)))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((EL:num->(real)list->real) (i:num)
                        (t:(real)list))
                        ((real_pow:real->num->real) (x:real) (i:num))) [4];
    (t:(real)list) = []
    ==> (!(x:real).
             ~((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list) =
               [])
             ==> (poly:(real)list->real->real)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list))
                 (x:real) =
                 (sum:(num->bool)->(num->real)->real)
                 (0..
                  (PRE:num->num)
                  ((LENGTH:(real)list->num)
                  ((CONS:real->(real)list->(real)list) (h:real)
                  (t:(real)list))))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((EL:num->(real)list->real) (i:num)
                      ((CONS:real->(real)list->(real)list) (h:real)
                      (t:(real)list)))
                      ((real_pow:real->num->real) (x:real) (i:num)))) [5]
    proof
      assume (t:(real)list) = [] [6];
      !(x:real).
          ~([(h:real)] = [])
          ==> (h:real) =
              (real_mul:real->real->real) (h:real)
              ((real_pow:real->num->real) (x:real) 0) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,6;
      !(x:real).
          ~([(h:real)] = [])
          ==> (h:real) =
              (real_mul:real->real->real)
              ((HD:(real)list->real) [(h:real)])
              ((real_pow:real->num->real) (x:real) 0) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [HD]),4,6,7;
      !(x:real).
          ~([(h:real)] = [])
          ==> (h:real) =
              (real_mul:real->real->real)
              ((EL:num->(real)list->real) 0 [(h:real)])
              ((real_pow:real->num->real) (x:real) 0) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [EL]),4,6,8;
      !(x:real).
          ~([(h:real)] = [])
          ==> (h:real) =
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num) [(h:real)])
                   ((real_pow:real->num->real) (x:real) (i:num)))
              0 [10]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (BETA_TAC)),4,6,9;
      !(x:real).
          ~([(h:real)] = [])
          ==> (h:real) =
              (sum:(num->bool)->(num->real)->real) {0}
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num) [(h:real)])
                   ((real_pow:real->num->real) (x:real) (i:num))) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [SUM_SING]),4,6,10;
      !(x:real).
          ~([(h:real)] = [])
          ==> (h:real) =
              (sum:(num->bool)->(num->real)->real) (0..0)
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num) [(h:real)])
                   ((real_pow:real->num->real) (x:real) (i:num))) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [NUMSEG_CONV (parse_term "0..0")]),4,6,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [POLY_CONST; LENGTH; PRE]),4,6,12;
    ~((t:(real)list) = [])
    ==> (!(x:real).
             ~((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list) =
               [])
             ==> (poly:(real)list->real->real)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list))
                 (x:real) =
                 (sum:(num->bool)->(num->real)->real)
                 (0..
                  (PRE:num->num)
                  ((LENGTH:(real)list->num)
                  ((CONS:real->(real)list->(real)list) (h:real)
                  (t:(real)list))))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((EL:num->(real)list->real) (i:num)
                      ((CONS:real->(real)list->(real)list) (h:real)
                      (t:(real)list)))
                      ((real_pow:real->num->real) (x:real) (i:num)))) [13]
    proof
      assume ~((t:(real)list) = []) [14];
      !(x:real).
          (real_add:real->real->real) (h:real)
          ((real_mul:real->real->real) (x:real)
          ((sum:(num->bool)->(num->real)->real)
           (0..
            (PRE:num->num) ((LENGTH:(real)list->num) (t:(real)list)))
          (\(i:num).
               (real_mul:real->real->real)
               ((EL:num->(real)list->real) (i:num) (t:(real)list))
               ((real_pow:real->num->real) (x:real) (i:num))))) =
          (real_add:real->real->real) (h:real)
          ((real_mul:real->real->real) (x:real)
          ((sum:(num->bool)->(num->real)->real)
           (0..
            (PRE:num->num) ((LENGTH:(real)list->num) (t:(real)list)))
          (\(i:num).
               (real_mul:real->real->real)
               ((EL:num->(real)list->real) (i:num) (t:(real)list))
               ((real_pow:real->num->real) (x:real) (i:num))))) [15]
        by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC []),4,14;
      !(x:real).
          (real_add:real->real->real) (h:real)
          ((real_mul:real->real->real) (x:real)
          ((sum:(num->bool)->(num->real)->real)
           (0..
            (PRE:num->num) ((LENGTH:(real)list->num) (t:(real)list)))
          (\(i:num).
               (real_mul:real->real->real)
               ((EL:num->(real)list->real) (i:num) (t:(real)list))
               ((real_pow:real->num->real) (x:real) (i:num))))) =
          (real_add:real->real->real) (h:real)
          ((real_mul:real->real->real) (x:real)
          ((sum:(num->bool)->(num->real)->real)
           (0..(LENGTH:(real)list->num) (t:(real)list) - 1)
          (\(i:num).
               (real_mul:real->real->real)
               ((EL:num->(real)list->real) (i:num) (t:(real)list))
               ((real_pow:real->num->real) (x:real) (i:num))))) [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lem004 = ASSUME (parse_term \"~((t:(real)list) = [])\") in\nlet lem005 = ONCE_REWRITE_RULE [GSYM LENGTH_EQ_NIL] lem004 in\nlet lem006 =\n  ONCE_REWRITE_RULE [ARITH_RULE (parse_term \"~(x = 0) <=> (1 <= x)\")] lem005 in\nlet lem017 =\n  ARITH_RULE\n    (parse_term\n       \"1 <= (LENGTH (t:(real)list))\\n                       ==> ((LENGTH t) - 1 = PRE (LENGTH t))\") in\nlet lem018 = MP lem017 lem006 in ONCE_REWRITE_TAC [lem018]"),4,14,15;
      !(x:real).
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
          ==> (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((sum:(num->bool)->(num->real)->real)
               (0..
                (PRE:num->num)
                ((LENGTH:(real)list->num) (t:(real)list)))
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num) (t:(real)list))
                   ((real_pow:real->num->real) (x:real) (i:num))))) =
              (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((sum:(num->bool)->(num->real)->real)
               (0..(LENGTH:(real)list->num) (t:(real)list) - 1)
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num) (t:(real)list))
                   ((real_pow:real->num->real) (x:real) (i:num))))) [17]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [NOT_CONS_NIL]),4,14,16;
      !(x:real).
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
          ==> (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
              (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((sum:(num->bool)->(num->real)->real)
               (0..(LENGTH:(real)list->num) (t:(real)list) - 1)
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num) (t:(real)list))
                   ((real_pow:real->num->real) (x:real) (i:num))))) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC []),4,14,17;
      !(x:real).
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
          ==> (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
              (real_add:real->real->real) (h:real)
              ((sum:(num->bool)->(num->real)->real)
               (0..(LENGTH:(real)list->num) (t:(real)list) - 1)
              (\(i:num).
                   (real_mul:real->real->real) (x:real)
                   ((real_mul:real->real->real)
                    ((EL:num->(real)list->real) (i:num) (t:(real)list))
                   ((real_pow:real->num->real) (x:real) (i:num))))) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [SUM_LMUL]),4,14,18;
      !(x:real).
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
          ==> (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
              (real_add:real->real->real) (h:real)
              ((sum:(num->bool)->(num->real)->real)
               (0..(LENGTH:(real)list->num) (t:(real)list) - 1)
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num) (t:(real)list))
                   ((real_mul:real->real->real) (x:real)
                   ((real_pow:real->num->real) (x:real) (i:num))))) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "(A:real) * B * C = B * (A * C)")]),4,14,19;
      !(x:real).
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
          ==> (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
              (real_add:real->real->real)
              ((real_mul:real->real->real) (h:real)
              ((real_of_num:num->real)1))
              ((sum:(num->bool)->(num->real)->real)
               (0..(LENGTH:(real)list->num) (t:(real)list) - 1)
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num) (t:(real)list))
                   ((real_mul:real->real->real) (x:real)
                   ((real_pow:real->num->real) (x:real) (i:num))))) [21]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_RID]),4,14,20;
      !(x:real).
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
          ==> (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
              (real_add:real->real->real)
              ((real_mul:real->real->real) (h:real)
              ((real_pow:real->num->real) (x:real) 0))
              ((sum:(num->bool)->(num->real)->real)
               (0..(LENGTH:(real)list->num) (t:(real)list) - 1)
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num) (t:(real)list))
                   ((real_pow:real->num->real) (x:real)
                   ((SUC:num->num) (i:num))))) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [real_pow]),4,14,21;
      !(x:real).
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
          ==> (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
              (real_add:real->real->real)
              ((real_mul:real->real->real) (h:real)
              ((real_pow:real->num->real) (x:real) 0))
              ((sum:(num->bool)->(num->real)->real)
               (0..(LENGTH:(real)list->num) (t:(real)list) - 1)
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) ((SUC:num->num) (i:num))
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   ((real_pow:real->num->real) (x:real)
                   ((SUC:num->num) (i:num))))) [23]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [EL; TL]),4,14,22;
      !(x:real).
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
          ==> (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
              (real_add:real->real->real)
              ((real_mul:real->real->real) (h:real)
              ((real_pow:real->num->real) (x:real) 0))
              ((sum:(num->bool)->(num->real)->real)
               (0..(LENGTH:(real)list->num) (t:(real)list) - 1)
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) ((i:num) + 1)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   ((real_pow:real->num->real) (x:real) ((i:num) + 1)))) [24]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [GSYM ADD1]),4,14,23;
      !(x:real).
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
          ==> (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
              (real_add:real->real->real)
              ((real_mul:real->real->real) (h:real)
              ((real_pow:real->num->real) (x:real) 0))
              ((sum:(num->bool)->(num->real)->real)
               (0..(LENGTH:(real)list->num) (t:(real)list) - 1)
              (\(i:num).
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((EL:num->(real)list->real) (i:num)
                        ((CONS:real->(real)list->(real)list) (h:real)
                        (t:(real)list)))
                        ((real_pow:real->num->real) (x:real) (i:num)))
                   ((i:num) + 1))) [25]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (BETA_TAC)),4,14,24;
      !(x:real).
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
          ==> (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
              (real_add:real->real->real)
              ((real_mul:real->real->real) (h:real)
              ((real_pow:real->num->real) (x:real) 0))
              ((sum:(num->bool)->(num->real)->real)
               (1..(LENGTH:(real)list->num) (t:(real)list))
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   ((real_pow:real->num->real) (x:real) (i:num)))) [26]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lem003 =\n  SPECL\n    [parse_term \"f:num->real\";\n    parse_term \"1\";\n    parse_term \"LENGTH (t:(real)list)\"] SUM_OFFSET_0 in\nlet lem004 = ASSUME (parse_term \"~((t:(real)list) = [])\") in\nlet lem005 = ONCE_REWRITE_RULE [GSYM LENGTH_EQ_NIL] lem004 in\nlet lem006 =\n  ONCE_REWRITE_RULE [ARITH_RULE (parse_term \"~(x = 0) <=> (1 <= x)\")] lem005 in\nlet lem007 = MP lem003 lem006 in ONCE_REWRITE_TAC [lem007]"),4,14,25;
      !(x:real).
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
          ==> (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
              (real_add:real->real->real)
              ((real_mul:real->real->real)
               ((EL:num->(real)list->real) 0
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))
              ((real_pow:real->num->real) (x:real) 0))
              ((sum:(num->bool)->(num->real)->real)
               (1..(LENGTH:(real)list->num) (t:(real)list))
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   ((real_pow:real->num->real) (x:real) (i:num)))) [27]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [EL; HD]),4,14,26;
      !(x:real).
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
          ==> (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
              (real_add:real->real->real)
              ((\(i:num).
                    (real_mul:real->real->real)
                    ((EL:num->(real)list->real) (i:num)
                    ((CONS:real->(real)list->(real)list) (h:real)
                    (t:(real)list)))
                    ((real_pow:real->num->real) (x:real) (i:num)))
              0)
              ((sum:(num->bool)->(num->real)->real)
               (1..(LENGTH:(real)list->num) (t:(real)list))
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   ((real_pow:real->num->real) (x:real) (i:num)))) [28]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (BETA_TAC)),4,14,27;
      !(x:real).
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
          ==> (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
              (real_add:real->real->real)
              ((sum:(num->bool)->(num->real)->real) {0}
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   ((real_pow:real->num->real) (x:real) (i:num))))
              ((sum:(num->bool)->(num->real)->real)
               (1..(LENGTH:(real)list->num) (t:(real)list))
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   ((real_pow:real->num->real) (x:real) (i:num)))) [29]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [SUM_SING]),4,14,28;
      !(x:real).
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
          ==> (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
              (real_add:real->real->real)
              ((sum:(num->bool)->(num->real)->real) (0..0)
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   ((real_pow:real->num->real) (x:real) (i:num))))
              ((sum:(num->bool)->(num->real)->real)
               (1..(LENGTH:(real)list->num) (t:(real)list))
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   ((real_pow:real->num->real) (x:real) (i:num)))) [30]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [NUMSEG_CONV (parse_term "0..0")]),4,14,29;
      !(x:real).
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
          ==> (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
              (real_add:real->real->real)
              ((sum:(num->bool)->(num->real)->real) (0..0)
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   ((real_pow:real->num->real) (x:real) (i:num))))
              ((sum:(num->bool)->(num->real)->real)
               (0 + 1..(LENGTH:(real)list->num) (t:(real)list))
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   ((real_pow:real->num->real) (x:real) (i:num)))) [31]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "0 + 1 = 1")]),4,14,30;
      !(x:real).
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
          ==> (real_add:real->real->real) (h:real)
              ((real_mul:real->real->real) (x:real)
              ((poly:(real)list->real->real) (t:(real)list) (x:real))) =
              (sum:(num->bool)->(num->real)->real)
              (0..(LENGTH:(real)list->num) (t:(real)list))
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   ((real_pow:real->num->real) (x:real) (i:num))) [32]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lem000 =\n  ARITH_RULE (parse_term \"0 <= 0 + 1 /\\\\ 0 <= (LENGTH (t:(real)list))\") in\nlet lem001 =\n  SPECL\n    [parse_term \"f:num->real\";\n    parse_term \"0\";\n    parse_term \"0\";\n    parse_term \"LENGTH (t:(real)list)\"] SUM_COMBINE_R in\nlet lem002 = MP lem001 lem000 in ONCE_REWRITE_TAC [GSYM lem002]"),4,14,31;
      !(x:real).
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
          ==> (poly:(real)list->real->real)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list))
              (x:real) =
              (sum:(num->bool)->(num->real)->real)
              (0..(LENGTH:(real)list->num) (t:(real)list))
              (\(i:num).
                   (real_mul:real->real->real)
                   ((EL:num->(real)list->real) (i:num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   ((real_pow:real->num->real) (x:real) (i:num))) [33]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [poly]),4,14,32;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [POLY_CONST; LENGTH; PRE]),4,14,33;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(t:(real)list) = []")),4,5,13;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let ITERATE_RADD_POLYADD = Miz3_inline.prove
 (`!n x f. iterate (+) (0..n) (\i.poly (f i) x) =
           poly (iterate (++) (0..n) f) x`,
  ("@binding:Library/poly.ml:1674:4:ITERATE_RADD_POLYADD:0", {miz|!(n:num) (x:real) (f:num->(real)list).
    (iterate:(real->real->real)->(num->bool)->(num->real)->real)
    (real_add:real->real->real)
    (0..(n:num))
    (\(i:num).
         (poly:(real)list->real->real) ((f:num->(real)list) (i:num))
         (x:real)) =
    (poly:(real)list->real->real)
    ((iterate:((real)list->(real)list->(real)list)->(num->bool)->(num->(real)list)->(real)list)
     (poly_add:(real)list->(real)list->(real)list)
     (0..(n:num))
    (f:num->(real)list))
    (x:real) [1]
proof
  !(x:real) (f:num->(real)list).
      (iterate:(real->real->real)->(num->bool)->(num->real)->real)
      (real_add:real->real->real)
      (0..0)
      (\(i:num).
           (poly:(real)list->real->real) ((f:num->(real)list) (i:num))
           (x:real)) =
      (poly:(real)list->real->real)
      ((iterate:((real)list->(real)list->(real)list)->(num->bool)->(num->(real)list)->(real)list)
       (poly_add:(real)list->(real)list->(real)list)
       (0..0)
      (f:num->(real)list))
      (x:real) [2] by ASM_SIMP_TAC
  [ITERATE_CLAUSES_NUMSEG;
  MONOIDAL_REAL_ADD;
  MONOIDAL_POLY_ADD;
  LE_0;
  POLY_ADD];
  !(n:num).
      (!(x:real) (f:num->(real)list).
           (iterate:(real->real->real)->(num->bool)->(num->real)->real)
           (real_add:real->real->real)
           (0..(n:num))
           (\(i:num).
                (poly:(real)list->real->real)
                ((f:num->(real)list) (i:num))
                (x:real)) =
           (poly:(real)list->real->real)
           ((iterate:((real)list->(real)list->(real)list)->(num->bool)->(num->(real)list)->(real)list)
            (poly_add:(real)list->(real)list->(real)list)
            (0..(n:num))
           (f:num->(real)list))
           (x:real))
      ==> (!(x:real) (f:num->(real)list).
               (iterate:(real->real->real)->(num->bool)->(num->real)->real)
               (real_add:real->real->real)
               (0..(SUC:num->num) (n:num))
               (\(i:num).
                    (poly:(real)list->real->real)
                    ((f:num->(real)list) (i:num))
                    (x:real)) =
               (poly:(real)list->real->real)
               ((iterate:((real)list->(real)list->(real)list)->(num->bool)->(num->(real)list)->(real)list)
                (poly_add:(real)list->(real)list->(real)list)
                (0..(SUC:num->num) (n:num))
               (f:num->(real)list))
               (x:real)) [3]
  proof
    let n be num;
    assume !(x:real) (f:num->(real)list).
               (iterate:(real->real->real)->(num->bool)->(num->real)->real)
               (real_add:real->real->real)
               (0..(n:num))
               (\(i:num).
                    (poly:(real)list->real->real)
                    ((f:num->(real)list) (i:num))
                    (x:real)) =
               (poly:(real)list->real->real)
               ((iterate:((real)list->(real)list->(real)list)->(num->bool)->(num->(real)list)->(real)list)
                (poly_add:(real)list->(real)list->(real)list)
                (0..(n:num))
               (f:num->(real)list))
               (x:real) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [ITERATE_CLAUSES_NUMSEG;
  MONOIDAL_REAL_ADD;
  MONOIDAL_POLY_ADD;
  LE_0;
  POLY_ADD]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now we're finished with polynomials...                                    *)
(* ------------------------------------------------------------------------- *)

do_list reduce_interface
 ["divides",`poly_divides:real list->real list->bool`;
  "exp",`poly_exp:real list -> num -> real list`;
  "diff",`poly_diff:real list->real list`];;

unparse_as_infix "exp";;

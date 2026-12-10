(* ========================================================================= *)
(* Properties of complex polynomials (not canonically represented).          *)
(* ========================================================================= *)

needs "Complex/complexnumbers.ml";;

prioritize_complex();;

parse_as_infix("++",(16,"right"));;
parse_as_infix("**",(20,"right"));;
parse_as_infix("##",(20,"right"));;
parse_as_infix("divides",(14,"right"));;
parse_as_infix("exp",(22,"right"));;

do_list override_interface
  ["++",`poly_add:complex list->complex list->complex list`;
   "**",`poly_mul:complex list->complex list->complex list`;
   "##",`poly_cmul:complex->complex list->complex list`;
   "neg",`poly_neg:complex list->complex list`;
   "divides",`poly_divides:complex list->complex list->bool`;
   "exp",`poly_exp:complex list -> num -> complex list`;
   "diff",`poly_diff:complex list->complex list`];;

let SIMPLE_COMPLEX_ARITH tm = prove(tm,SIMPLE_COMPLEX_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Polynomials.                                                              *)
(* ------------------------------------------------------------------------- *)

let poly = new_recursive_definition list_RECURSION
  `(poly [] x = Cx(&0)) /\
   (poly (CONS h t) x = h + x * poly t x)`;;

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
  `neg = (##) (--(Cx(&1)))`;;

let poly_mul = new_recursive_definition list_RECURSION
  `([] ** l2 = []) /\
   ((CONS h t) ** l2 =
        if t = [] then h ## l2
        else (h ## l2) ++ CONS (Cx(&0)) (t ** l2))`;;

let poly_exp = new_recursive_definition num_RECURSION
  `(p exp 0 = [Cx(&1)]) /\
   (p exp (SUC n) = p ** p exp n)`;;

(* ------------------------------------------------------------------------- *)
(* Useful clausifications.                                                   *)
(* ------------------------------------------------------------------------- *)

let POLY_ADD_CLAUSES = Miz3_inline.prove
 (`([] ++ p2 = p2) /\
   (p1 ++ [] = p1) /\
   ((CONS h1 t1) ++ (CONS h2 t2) = CONS (h1 + h2) (t1 ++ t2))`,
  ("@binding:Complex/cpoly.ml:65:4:POLY_ADD_CLAUSES:0", {miz|parameter p2 p1 t1 t2 be (complex)list;
parameter h1 h2 be complex;
(poly_add:(complex)list->(complex)list->(complex)list) []
(p2:(complex)list) =
(p2:(complex)list) /\
(poly_add:(complex)list->(complex)list->(complex)list)
(p1:(complex)list)
[] =
(p1:(complex)list) /\
(poly_add:(complex)list->(complex)list->(complex)list)
((CONS:complex->(complex)list->(complex)list) (h1:complex)
(t1:(complex)list))
((CONS:complex->(complex)list->(complex)list) (h2:complex)
(t2:(complex)list)) =
(CONS:complex->(complex)list->(complex)list)
((complex_add:complex->complex->complex) (h1:complex) (h2:complex))
((poly_add:(complex)list->(complex)list->(complex)list)
 (t1:(complex)list)
(t2:(complex)list)) [1]
proof
  (poly_add:(complex)list->(complex)list->(complex)list) [] [] = [] [2]
    by ASM_REWRITE_TAC [poly_add];
  !(h:complex) (t:(complex)list).
      (poly_add:(complex)list->(complex)list->(complex)list)
      (t:(complex)list)
      [] =
      (t:(complex)list)
      ==> (poly_add:(complex)list->(complex)list->(complex)list)
          ((CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list))
          [] =
          (CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list) [3]
  proof
    let h be complex;
    let t be (complex)list;
    assume (poly_add:(complex)list->(complex)list->(complex)list)
           (t:(complex)list)
           [] =
           (t:(complex)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [poly_add]),4;
  !(p1:(complex)list).
      (poly_add:(complex)list->(complex)list->(complex)list)
      (p1:(complex)list)
      [] =
      (p1:(complex)list) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  (poly_add:(complex)list->(complex)list->(complex)list)
  (p1:(complex)list)
  [] =
  (p1:(complex)list) [6]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "p1:complex list"), (parse_term "p1:complex list"))),5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly_add; NOT_CONS_NIL; HD; TL]),6;
|miz}));;

let POLY_CMUL_CLAUSES = Miz3_inline.prove
 (`(c ## [] = []) /\
   (c ## (CONS h t) = CONS (c * h) (c ## t))`,
  ("@binding:Complex/cpoly.ml:73:4:POLY_CMUL_CLAUSES:0", {miz|parameter h c be complex;
parameter t be (complex)list;
(poly_cmul:complex->(complex)list->(complex)list) (c:complex) [] = [] /\
(poly_cmul:complex->(complex)list->(complex)list) (c:complex)
((CONS:complex->(complex)list->(complex)list) (h:complex)
(t:(complex)list)) =
(CONS:complex->(complex)list->(complex)list)
((complex_mul:complex->complex->complex) (c:complex) (h:complex))
((poly_cmul:complex->(complex)list->(complex)list) (c:complex)
(t:(complex)list)) [1] by REWRITE_TAC [poly_cmul];
|miz}));;

let POLY_NEG_CLAUSES = Miz3_inline.prove
 (`(neg [] = []) /\
   (neg (CONS h t) = CONS (--h) (neg t))`,
  ("@binding:Complex/cpoly.ml:78:4:POLY_NEG_CLAUSES:0", {miz|parameter h be complex;
parameter t be (complex)list;
(poly_neg:(complex)list->(complex)list) [] = [] /\
(poly_neg:(complex)list->(complex)list)
((CONS:complex->(complex)list->(complex)list) (h:complex)
(t:(complex)list)) =
(CONS:complex->(complex)list->(complex)list)
((complex_neg:complex->complex) (h:complex))
((poly_neg:(complex)list->(complex)list) (t:(complex)list)) [1] by REWRITE_TAC [poly_neg; POLY_CMUL_CLAUSES; COMPLEX_MUL_LNEG; COMPLEX_MUL_LID];
|miz}));;

let POLY_MUL_CLAUSES = Miz3_inline.prove
 (`([] ** p2 = []) /\
   ([h1] ** p2 = h1 ## p2) /\
   ((CONS h1 (CONS k1 t1)) ** p2 =
        h1 ## p2 ++ CONS (Cx(&0)) (CONS k1 t1 ** p2))`,
  ("@binding:Complex/cpoly.ml:84:4:POLY_MUL_CLAUSES:0", {miz|parameter h1 k1 be complex;
parameter t1 p2 be (complex)list;
(poly_mul:(complex)list->(complex)list->(complex)list) []
(p2:(complex)list) =
[] /\
(poly_mul:(complex)list->(complex)list->(complex)list) [(h1:complex)]
(p2:(complex)list) =
(poly_cmul:complex->(complex)list->(complex)list) (h1:complex)
(p2:(complex)list) /\
(poly_mul:(complex)list->(complex)list->(complex)list)
((CONS:complex->(complex)list->(complex)list) (h1:complex)
((CONS:complex->(complex)list->(complex)list) (k1:complex)
(t1:(complex)list)))
(p2:(complex)list) =
(poly_add:(complex)list->(complex)list->(complex)list)
((poly_cmul:complex->(complex)list->(complex)list) (h1:complex)
(p2:(complex)list))
((CONS:complex->(complex)list->(complex)list)
 ((Cx:real->complex) ((real_of_num:num->real)0))
((poly_mul:(complex)list->(complex)list->(complex)list)
 ((CONS:complex->(complex)list->(complex)list) (k1:complex)
 (t1:(complex)list))
(p2:(complex)list))) [1] by REWRITE_TAC [poly_mul; NOT_CONS_NIL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Various natural consequences of syntactic definitions.                    *)
(* ------------------------------------------------------------------------- *)

let POLY_ADD = Miz3_inline.prove
 (`!p1 p2 x. poly (p1 ++ p2) x = poly p1 x + poly p2 x`,
  ("@binding:Complex/cpoly.ml:95:4:POLY_ADD:0", {miz|!(p1:(complex)list) (p2:(complex)list) (x:complex).
    (poly:(complex)list->complex->complex)
    ((poly_add:(complex)list->(complex)list->(complex)list)
     (p1:(complex)list)
    (p2:(complex)list))
    (x:complex) =
    (complex_add:complex->complex->complex)
    ((poly:(complex)list->complex->complex) (p1:(complex)list)
    (x:complex))
    ((poly:(complex)list->complex->complex) (p2:(complex)list)
    (x:complex)) [1]
proof
  !(p2:(complex)list) (x:complex).
      (poly:(complex)list->complex->complex)
      ((poly_add:(complex)list->(complex)list->(complex)list) []
      (p2:(complex)list))
      (x:complex) =
      (complex_add:complex->complex->complex)
      ((poly:(complex)list->complex->complex) [] (x:complex))
      ((poly:(complex)list->complex->complex) (p2:(complex)list)
      (x:complex)) [2] by REWRITE_TAC [poly_add; poly; COMPLEX_ADD_LID];
  !(h:complex) (t:(complex)list).
      (!(p2:(complex)list) (x:complex).
           (poly:(complex)list->complex->complex)
           ((poly_add:(complex)list->(complex)list->(complex)list)
            (t:(complex)list)
           (p2:(complex)list))
           (x:complex) =
           (complex_add:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (t:(complex)list)
           (x:complex))
           ((poly:(complex)list->complex->complex) (p2:(complex)list)
           (x:complex)))
      ==> (!(p2:(complex)list) (x:complex).
               (poly:(complex)list->complex->complex)
               ((poly_add:(complex)list->(complex)list->(complex)list)
                ((CONS:complex->(complex)list->(complex)list)
                 (h:complex)
                (t:(complex)list))
               (p2:(complex)list))
               (x:complex) =
               (complex_add:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                ((CONS:complex->(complex)list->(complex)list)
                 (h:complex)
                (t:(complex)list))
               (x:complex))
               ((poly:(complex)list->complex->complex)
                (p2:(complex)list)
               (x:complex))) [3]
  proof
    let h be complex;
    let t be (complex)list;
    assume !(p2:(complex)list) (x:complex).
               (poly:(complex)list->complex->complex)
               ((poly_add:(complex)list->(complex)list->(complex)list)
                (t:(complex)list)
               (p2:(complex)list))
               (x:complex) =
               (complex_add:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                (t:(complex)list)
               (x:complex))
               ((poly:(complex)list->complex->complex)
                (p2:(complex)list)
               (x:complex)) [4];
    (((!) :(complex->bool)->bool)
    (\(x :complex).
    ((((=) :complex->complex->bool)
      (((poly :(complex)list->complex->complex)
        ((((COND :bool->(complex)list->(complex)list->(complex)list)
           ((((=) :(complex)list->(complex)list->bool)
             (NIL :(complex)list)) (NIL :(complex)list)))
          (((CONS :complex->(complex)list->(complex)list) (h :complex))
           (t :(complex)list)))
         (((CONS :complex->(complex)list->(complex)list)
           (((complex_add :complex->complex->complex) (h :complex))
            ((HD :(complex)list->complex) (NIL :(complex)list))))
          (((poly_add :(complex)list->(complex)list->(complex)list)
            (t :(complex)list))
           ((TL :(complex)list->(complex)list) (NIL :(complex)list))))))
       (x :complex)))
     (((complex_add :complex->complex->complex)
       (((complex_add :complex->complex->complex) (h :complex))
        (((complex_mul :complex->complex->complex) (x :complex))
         (((poly :(complex)list->complex->complex) (t :(complex)list))
          (x :complex)))))
      (((poly :(complex)list->complex->complex) (NIL :(complex)list))
       (x :complex)))))) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [NOT_CONS_NIL; HD; TL; poly; COMPLEX_ADD_RID]),4;
    !(h':complex) (t':(complex)list).
        (!(x:complex).
             (poly:(complex)list->complex->complex)
             (if (t':(complex)list) = []
              then (CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                   (t:(complex)list)
              else (CONS:complex->(complex)list->(complex)list)
                   ((complex_add:complex->complex->complex) (h:complex)
                   ((HD:(complex)list->complex) (t':(complex)list)))
                   ((poly_add:(complex)list->(complex)list->(complex)list)
                    (t:(complex)list)
                   ((TL:(complex)list->(complex)list)
                   (t':(complex)list))))
             (x:complex) =
             (complex_add:complex->complex->complex)
             ((complex_add:complex->complex->complex) (h:complex)
             ((complex_mul:complex->complex->complex) (x:complex)
             ((poly:(complex)list->complex->complex) (t:(complex)list)
             (x:complex))))
             ((poly:(complex)list->complex->complex) (t':(complex)list)
             (x:complex)))
        ==> (!(x:complex).
                 (poly:(complex)list->complex->complex)
                 (if (CONS:complex->(complex)list->(complex)list)
                     (h':complex)
                     (t':(complex)list) =
                     []
                  then (CONS:complex->(complex)list->(complex)list)
                       (h:complex)
                       (t:(complex)list)
                  else (CONS:complex->(complex)list->(complex)list)
                       ((complex_add:complex->complex->complex)
                        (h:complex)
                       ((HD:(complex)list->complex)
                       ((CONS:complex->(complex)list->(complex)list)
                        (h':complex)
                       (t':(complex)list))))
                       ((poly_add:(complex)list->(complex)list->(complex)list)
                        (t:(complex)list)
                       ((TL:(complex)list->(complex)list)
                       ((CONS:complex->(complex)list->(complex)list)
                        (h':complex)
                       (t':(complex)list)))))
                 (x:complex) =
                 (complex_add:complex->complex->complex)
                 ((complex_add:complex->complex->complex) (h:complex)
                 ((complex_mul:complex->complex->complex) (x:complex)
                 ((poly:(complex)list->complex->complex)
                  (t:(complex)list)
                 (x:complex))))
                 ((poly:(complex)list->complex->complex)
                  ((CONS:complex->(complex)list->(complex)list)
                   (h':complex)
                  (t':(complex)list))
                 (x:complex))) [6]
    proof
      let h' be complex;
      let t' be (complex)list;
      assume !(x:complex).
               (poly:(complex)list->complex->complex)
               (if (t':(complex)list) = []
                then (CONS:complex->(complex)list->(complex)list)
                     (h:complex)
                     (t:(complex)list)
                else (CONS:complex->(complex)list->(complex)list)
                     ((complex_add:complex->complex->complex)
                      (h:complex)
                     ((HD:(complex)list->complex) (t':(complex)list)))
                     ((poly_add:(complex)list->(complex)list->(complex)list)
                      (t:(complex)list)
                     ((TL:(complex)list->(complex)list)
                     (t':(complex)list))))
               (x:complex) =
               (complex_add:complex->complex->complex)
               ((complex_add:complex->complex->complex) (h:complex)
               ((complex_mul:complex->complex->complex) (x:complex)
               ((poly:(complex)list->complex->complex)
                (t:(complex)list)
               (x:complex))))
               ((poly:(complex)list->complex->complex)
                (t':(complex)list)
               (x:complex)) [7];
      !(x:complex).
          (complex_add:complex->complex->complex)
          ((complex_add:complex->complex->complex) (h:complex)
          (h':complex))
          ((complex_mul:complex->complex->complex) (x:complex)
          ((complex_add:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (t:(complex)list)
           (x:complex))
          ((poly:(complex)list->complex->complex) (t':(complex)list)
          (x:complex)))) =
          (complex_add:complex->complex->complex)
          ((complex_add:complex->complex->complex) (h:complex)
          ((complex_mul:complex->complex->complex) (x:complex)
          ((poly:(complex)list->complex->complex) (t:(complex)list)
          (x:complex))))
          ((complex_add:complex->complex->complex) (h':complex)
          ((complex_mul:complex->complex->complex) (x:complex)
          ((poly:(complex)list->complex->complex) (t':(complex)list)
          (x:complex)))) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (SIMPLE_COMPLEX_ARITH_TAC),4,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [NOT_CONS_NIL; HD; TL; poly; COMPLEX_ADD_RID]),4,7,8;
    !(p2:(complex)list) (x:complex).
        (poly:(complex)list->complex->complex)
        (if (p2:(complex)list) = []
         then (CONS:complex->(complex)list->(complex)list) (h:complex)
              (t:(complex)list)
         else (CONS:complex->(complex)list->(complex)list)
              ((complex_add:complex->complex->complex) (h:complex)
              ((HD:(complex)list->complex) (p2:(complex)list)))
              ((poly_add:(complex)list->(complex)list->(complex)list)
               (t:(complex)list)
              ((TL:(complex)list->(complex)list) (p2:(complex)list))))
        (x:complex) =
        (complex_add:complex->complex->complex)
        ((complex_add:complex->complex->complex) (h:complex)
        ((complex_mul:complex->complex->complex) (x:complex)
        ((poly:(complex)list->complex->complex) (t:(complex)list)
        (x:complex))))
        ((poly:(complex)list->complex->complex) (p2:(complex)list)
        (x:complex)) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly_add; poly; COMPLEX_ADD_LID]),4,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let POLY_CMUL = Miz3_inline.prove
 (`!p c x. poly (c ## p) x = c * poly p x`,
  ("@binding:Complex/cpoly.ml:102:4:POLY_CMUL:0", {miz|!(p:(complex)list) (c:complex) (x:complex).
    (poly:(complex)list->complex->complex)
    ((poly_cmul:complex->(complex)list->(complex)list) (c:complex)
    (p:(complex)list))
    (x:complex) =
    (complex_mul:complex->complex->complex) (c:complex)
    ((poly:(complex)list->complex->complex) (p:(complex)list)
    (x:complex)) [1]
proof
  !(c:complex).
      (Cx:real->complex) ((real_of_num:num->real)0) =
      (complex_mul:complex->complex->complex) (c:complex)
      ((Cx:real->complex) ((real_of_num:num->real)0)) [2]
    by SIMPLE_COMPLEX_ARITH_TAC;
  !(c:complex) (x:complex).
      (poly:(complex)list->complex->complex)
      ((poly_cmul:complex->(complex)list->(complex)list) (c:complex)
      [])
      (x:complex) =
      (complex_mul:complex->complex->complex) (c:complex)
      ((poly:(complex)list->complex->complex) [] (x:complex)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [poly; poly_cmul]),2;
  !(h:complex) (t:(complex)list).
      (!(c:complex) (x:complex).
           (poly:(complex)list->complex->complex)
           ((poly_cmul:complex->(complex)list->(complex)list)
            (c:complex)
           (t:(complex)list))
           (x:complex) =
           (complex_mul:complex->complex->complex) (c:complex)
           ((poly:(complex)list->complex->complex) (t:(complex)list)
           (x:complex)))
      ==> (!(c:complex) (x:complex).
               (poly:(complex)list->complex->complex)
               ((poly_cmul:complex->(complex)list->(complex)list)
                (c:complex)
               ((CONS:complex->(complex)list->(complex)list)
                (h:complex)
               (t:(complex)list)))
               (x:complex) =
               (complex_mul:complex->complex->complex) (c:complex)
               ((poly:(complex)list->complex->complex)
                ((CONS:complex->(complex)list->(complex)list)
                 (h:complex)
                (t:(complex)list))
               (x:complex))) [4]
  proof
    let h be complex;
    let t be (complex)list;
    assume !(c:complex) (x:complex).
               (poly:(complex)list->complex->complex)
               ((poly_cmul:complex->(complex)list->(complex)list)
                (c:complex)
               (t:(complex)list))
               (x:complex) =
               (complex_mul:complex->complex->complex) (c:complex)
               ((poly:(complex)list->complex->complex)
                (t:(complex)list)
               (x:complex)) [5];
    !(c:complex) (x:complex).
        (complex_add:complex->complex->complex)
        ((complex_mul:complex->complex->complex) (c:complex)
        (h:complex))
        ((complex_mul:complex->complex->complex) (x:complex)
        ((complex_mul:complex->complex->complex) (c:complex)
        ((poly:(complex)list->complex->complex) (t:(complex)list)
        (x:complex)))) =
        (complex_mul:complex->complex->complex) (c:complex)
        ((complex_add:complex->complex->complex) (h:complex)
        ((complex_mul:complex->complex->complex) (x:complex)
        ((poly:(complex)list->complex->complex) (t:(complex)list)
        (x:complex)))) [6]
      by MIZ3_HOL_CONTEXT [""] (SIMPLE_COMPLEX_ARITH_TAC),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [poly; poly_cmul]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
|miz}));;

let POLY_NEG = Miz3_inline.prove
 (`!p x. poly (neg p) x = --(poly p x)`,
  ("@binding:Complex/cpoly.ml:107:4:POLY_NEG:0", {miz|!(p:(complex)list) (x:complex).
    (poly:(complex)list->complex->complex)
    ((poly_neg:(complex)list->(complex)list) (p:(complex)list))
    (x:complex) =
    (complex_neg:complex->complex)
    ((poly:(complex)list->complex->complex) (p:(complex)list)
    (x:complex)) [1]
proof
  !(p:(complex)list) (x:complex).
      (complex_mul:complex->complex->complex)
      ((complex_neg:complex->complex)
      ((Cx:real->complex) ((real_of_num:num->real)1)))
      ((poly:(complex)list->complex->complex) (p:(complex)list)
      (x:complex)) =
      (complex_neg:complex->complex)
      ((poly:(complex)list->complex->complex) (p:(complex)list)
      (x:complex)) [2] by SIMPLE_COMPLEX_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly_neg; POLY_CMUL]),2;
|miz}));;

let POLY_MUL = Miz3_inline.prove
 (`!x p1 p2. poly (p1 ** p2) x = poly p1 x * poly p2 x`,
  ("@binding:Complex/cpoly.ml:112:4:POLY_MUL:0", {miz|!(x:complex) (p1:(complex)list) (p2:(complex)list).
    (poly:(complex)list->complex->complex)
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     (p1:(complex)list)
    (p2:(complex)list))
    (x:complex) =
    (complex_mul:complex->complex->complex)
    ((poly:(complex)list->complex->complex) (p1:(complex)list)
    (x:complex))
    ((poly:(complex)list->complex->complex) (p2:(complex)list)
    (x:complex)) [1]
proof
  let x be complex;
  !(p2:(complex)list).
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list) []
      (p2:(complex)list))
      (x:complex) =
      (complex_mul:complex->complex->complex)
      ((poly:(complex)list->complex->complex) [] (x:complex))
      ((poly:(complex)list->complex->complex) (p2:(complex)list)
      (x:complex)) [2]
    by REWRITE_TAC [poly_mul; poly; COMPLEX_MUL_LZERO; POLY_CMUL; POLY_ADD];
  !(h:complex) (t:(complex)list).
      (!(p2:(complex)list).
           (poly:(complex)list->complex->complex)
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            (t:(complex)list)
           (p2:(complex)list))
           (x:complex) =
           (complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (t:(complex)list)
           (x:complex))
           ((poly:(complex)list->complex->complex) (p2:(complex)list)
           (x:complex)))
      ==> (!(p2:(complex)list).
               (poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                ((CONS:complex->(complex)list->(complex)list)
                 (h:complex)
                (t:(complex)list))
               (p2:(complex)list))
               (x:complex) =
               (complex_mul:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                ((CONS:complex->(complex)list->(complex)list)
                 (h:complex)
                (t:(complex)list))
               (x:complex))
               ((poly:(complex)list->complex->complex)
                (p2:(complex)list)
               (x:complex))) [3]
  proof
    let h be complex;
    let t be (complex)list;
    assume !(p2:(complex)list).
               (poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                (t:(complex)list)
               (p2:(complex)list))
               (x:complex) =
               (complex_mul:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                (t:(complex)list)
               (x:complex))
               ((poly:(complex)list->complex->complex)
                (p2:(complex)list)
               (x:complex)) [4];
    (((!) :(complex->bool)->bool)
    (\(h :complex).
    (((!) :((complex)list->bool)->bool)
    (\(p2 :(complex)list).
    ((((=) :complex->complex->bool)
      (((poly :(complex)list->complex->complex)
        ((((COND :bool->(complex)list->(complex)list->(complex)list)
           ((((=) :(complex)list->(complex)list->bool)
             (NIL :(complex)list)) (NIL :(complex)list)))
          (((poly_cmul :complex->(complex)list->(complex)list)
            (h :complex)) (p2 :(complex)list)))
         (((poly_add :(complex)list->(complex)list->(complex)list)
           (((poly_cmul :complex->(complex)list->(complex)list)
             (h :complex)) (p2 :(complex)list)))
          (((CONS :complex->(complex)list->(complex)list)
            ((Cx :real->complex)
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
           (((poly_mul :(complex)list->(complex)list->(complex)list)
             (NIL :(complex)list)) (p2 :(complex)list))))))
       (x :complex)))
     (((complex_mul :complex->complex->complex)
       (((complex_add :complex->complex->complex) (h :complex))
        (((complex_mul :complex->complex->complex) (x :complex))
         (((poly :(complex)list->complex->complex)
           (NIL :(complex)list)) (x :complex)))))
      (((poly :(complex)list->complex->complex) (p2 :(complex)list))
       (x :complex)))))))) [5] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC
  [poly_mul;
  POLY_CMUL;
  POLY_ADD;
  poly;
  POLY_CMUL;
  COMPLEX_MUL_RZERO;
  COMPLEX_ADD_RID;
  NOT_CONS_NIL]),4;
    !(h:complex) (t':(complex)list).
        (!(h:complex) (p2:(complex)list).
             (poly:(complex)list->complex->complex)
             (if (t':(complex)list) = []
              then (poly_cmul:complex->(complex)list->(complex)list)
                   (h:complex)
                   (p2:(complex)list)
              else (poly_add:(complex)list->(complex)list->(complex)list)
                   ((poly_cmul:complex->(complex)list->(complex)list)
                    (h:complex)
                   (p2:(complex)list))
                   ((CONS:complex->(complex)list->(complex)list)
                    ((Cx:real->complex) ((real_of_num:num->real)0))
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (t':(complex)list)
                   (p2:(complex)list))))
             (x:complex) =
             (complex_mul:complex->complex->complex)
             ((complex_add:complex->complex->complex) (h:complex)
             ((complex_mul:complex->complex->complex) (x:complex)
             ((poly:(complex)list->complex->complex) (t':(complex)list)
             (x:complex))))
             ((poly:(complex)list->complex->complex) (p2:(complex)list)
             (x:complex)))
        ==> (!(h':complex) (p2:(complex)list).
                 (poly:(complex)list->complex->complex)
                 (if (CONS:complex->(complex)list->(complex)list)
                     (h:complex)
                     (t':(complex)list) =
                     []
                  then (poly_cmul:complex->(complex)list->(complex)list)
                       (h':complex)
                       (p2:(complex)list)
                  else (poly_add:(complex)list->(complex)list->(complex)list)
                       ((poly_cmul:complex->(complex)list->(complex)list)
                        (h':complex)
                       (p2:(complex)list))
                       ((CONS:complex->(complex)list->(complex)list)
                        ((Cx:real->complex) ((real_of_num:num->real)0))
                       ((poly_mul:(complex)list->(complex)list->(complex)list)
                        ((CONS:complex->(complex)list->(complex)list)
                         (h:complex)
                        (t':(complex)list))
                       (p2:(complex)list))))
                 (x:complex) =
                 (complex_mul:complex->complex->complex)
                 ((complex_add:complex->complex->complex) (h':complex)
                 ((complex_mul:complex->complex->complex) (x:complex)
                 ((poly:(complex)list->complex->complex)
                  ((CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                  (t':(complex)list))
                 (x:complex))))
                 ((poly:(complex)list->complex->complex)
                  (p2:(complex)list)
                 (x:complex))) [6]
    proof
      let h be complex;
      let t' be (complex)list;
      assume !(h:complex) (p2:(complex)list).
                 (poly:(complex)list->complex->complex)
                 (if (t':(complex)list) = []
                  then (poly_cmul:complex->(complex)list->(complex)list)
                       (h:complex)
                       (p2:(complex)list)
                  else (poly_add:(complex)list->(complex)list->(complex)list)
                       ((poly_cmul:complex->(complex)list->(complex)list)
                        (h:complex)
                       (p2:(complex)list))
                       ((CONS:complex->(complex)list->(complex)list)
                        ((Cx:real->complex) ((real_of_num:num->real)0))
                       ((poly_mul:(complex)list->(complex)list->(complex)list)
                        (t':(complex)list)
                       (p2:(complex)list))))
                 (x:complex) =
                 (complex_mul:complex->complex->complex)
                 ((complex_add:complex->complex->complex) (h:complex)
                 ((complex_mul:complex->complex->complex) (x:complex)
                 ((poly:(complex)list->complex->complex)
                  (t':(complex)list)
                 (x:complex))))
                 ((poly:(complex)list->complex->complex)
                  (p2:(complex)list)
                 (x:complex)) [7];
      !(h':complex) (p2:(complex)list).
          (complex_add:complex->complex->complex)
          ((complex_mul:complex->complex->complex) (h':complex)
          ((poly:(complex)list->complex->complex) (p2:(complex)list)
          (x:complex)))
          ((complex_add:complex->complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)0))
          ((complex_mul:complex->complex->complex) (x:complex)
          ((complex_mul:complex->complex->complex)
           ((complex_add:complex->complex->complex) (h:complex)
           ((complex_mul:complex->complex->complex) (x:complex)
           ((poly:(complex)list->complex->complex) (t':(complex)list)
           (x:complex))))
          ((poly:(complex)list->complex->complex) (p2:(complex)list)
          (x:complex))))) =
          (complex_mul:complex->complex->complex)
          ((complex_add:complex->complex->complex) (h':complex)
          ((complex_mul:complex->complex->complex) (x:complex)
          ((complex_add:complex->complex->complex) (h:complex)
          ((complex_mul:complex->complex->complex) (x:complex)
          ((poly:(complex)list->complex->complex) (t':(complex)list)
          (x:complex))))))
          ((poly:(complex)list->complex->complex) (p2:(complex)list)
          (x:complex)) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (SIMPLE_COMPLEX_ARITH_TAC),4,7;
      !(h':complex) (p2:(complex)list).
          (complex_add:complex->complex->complex)
          ((complex_mul:complex->complex->complex) (h':complex)
          ((poly:(complex)list->complex->complex) (p2:(complex)list)
          (x:complex)))
          ((complex_add:complex->complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)0))
          ((complex_mul:complex->complex->complex) (x:complex)
          ((poly:(complex)list->complex->complex)
           (if (t':(complex)list) = []
            then (poly_cmul:complex->(complex)list->(complex)list)
                 (h:complex)
                 (p2:(complex)list)
            else (poly_add:(complex)list->(complex)list->(complex)list)
                 ((poly_cmul:complex->(complex)list->(complex)list)
                  (h:complex)
                 (p2:(complex)list))
                 ((CONS:complex->(complex)list->(complex)list)
                  ((Cx:real->complex) ((real_of_num:num->real)0))
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  (t':(complex)list)
                 (p2:(complex)list))))
          (x:complex)))) =
          (complex_mul:complex->complex->complex)
          ((complex_add:complex->complex->complex) (h':complex)
          ((complex_mul:complex->complex->complex) (x:complex)
          ((complex_add:complex->complex->complex) (h:complex)
          ((complex_mul:complex->complex->complex) (x:complex)
          ((poly:(complex)list->complex->complex) (t':(complex)list)
          (x:complex))))))
          ((poly:(complex)list->complex->complex) (p2:(complex)list)
          (x:complex)) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [POLY_ADD; POLY_CMUL; poly]),4,7,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [poly_mul;
  POLY_CMUL;
  POLY_ADD;
  poly;
  POLY_CMUL;
  COMPLEX_MUL_RZERO;
  COMPLEX_ADD_RID;
  NOT_CONS_NIL]),4,7,9;
    !(t:(complex)list) (h:complex) (p2:(complex)list).
        (poly:(complex)list->complex->complex)
        (if (t:(complex)list) = []
         then (poly_cmul:complex->(complex)list->(complex)list)
              (h:complex)
              (p2:(complex)list)
         else (poly_add:(complex)list->(complex)list->(complex)list)
              ((poly_cmul:complex->(complex)list->(complex)list)
               (h:complex)
              (p2:(complex)list))
              ((CONS:complex->(complex)list->(complex)list)
               ((Cx:real->complex) ((real_of_num:num->real)0))
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (t:(complex)list)
              (p2:(complex)list))))
        (x:complex) =
        (complex_mul:complex->complex->complex)
        ((complex_add:complex->complex->complex) (h:complex)
        ((complex_mul:complex->complex->complex) (x:complex)
        ((poly:(complex)list->complex->complex) (t:(complex)list)
        (x:complex))))
        ((poly:(complex)list->complex->complex) (p2:(complex)list)
        (x:complex)) [10]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
    !(h:complex) (p2:(complex)list).
        (poly:(complex)list->complex->complex)
        (if (t:(complex)list) = []
         then (poly_cmul:complex->(complex)list->(complex)list)
              (h:complex)
              (p2:(complex)list)
         else (poly_add:(complex)list->(complex)list->(complex)list)
              ((poly_cmul:complex->(complex)list->(complex)list)
               (h:complex)
              (p2:(complex)list))
              ((CONS:complex->(complex)list->(complex)list)
               ((Cx:real->complex) ((real_of_num:num->real)0))
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (t:(complex)list)
              (p2:(complex)list))))
        (x:complex) =
        (complex_mul:complex->complex->complex)
        ((complex_add:complex->complex->complex) (h:complex)
        ((complex_mul:complex->complex->complex) (x:complex)
        ((poly:(complex)list->complex->complex) (t:(complex)list)
        (x:complex))))
        ((poly:(complex)list->complex->complex) (p2:(complex)list)
        (x:complex)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "t:complex list"), (parse_term "t:complex list"))),4,10;
    !(p2:(complex)list).
        (poly:(complex)list->complex->complex)
        (if (t:(complex)list) = []
         then (poly_cmul:complex->(complex)list->(complex)list)
              (h:complex)
              (p2:(complex)list)
         else (poly_add:(complex)list->(complex)list->(complex)list)
              ((poly_cmul:complex->(complex)list->(complex)list)
               (h:complex)
              (p2:(complex)list))
              ((CONS:complex->(complex)list->(complex)list)
               ((Cx:real->complex) ((real_of_num:num->real)0))
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (t:(complex)list)
              (p2:(complex)list))))
        (x:complex) =
        (complex_mul:complex->complex->complex)
        ((complex_add:complex->complex->complex) (h:complex)
        ((complex_mul:complex->complex->complex) (x:complex)
        ((poly:(complex)list->complex->complex) (t:(complex)list)
        (x:complex))))
        ((poly:(complex)list->complex->complex) (p2:(complex)list)
        (x:complex)) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "h:complex"), (parse_term "h:complex"))),4,11;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly_mul; poly; COMPLEX_MUL_LZERO; POLY_CMUL; POLY_ADD]),4,12;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let POLY_EXP = Miz3_inline.prove
 (`!p n x. poly (p exp n) x = (poly p x) pow n`,
  ("@binding:Complex/cpoly.ml:124:4:POLY_EXP:0", {miz|!(p:(complex)list) (n:num) (x:complex).
    (poly:(complex)list->complex->complex)
    ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
    (n:num))
    (x:complex) =
    (complex_pow:complex->num->complex)
    ((poly:(complex)list->complex->complex) (p:(complex)list)
    (x:complex))
    (n:num) [1]
proof
  let p be (complex)list;
  !(x:complex).
      (complex_add:complex->complex->complex)
      ((Cx:real->complex) ((real_of_num:num->real)1))
      ((complex_mul:complex->complex->complex) (x:complex)
      ((Cx:real->complex) ((real_of_num:num->real)0))) =
      (Cx:real->complex) ((real_of_num:num->real)1) [2]
    by SIMPLE_COMPLEX_ARITH_TAC;
  !(x:complex).
      (poly:(complex)list->complex->complex)
      [(Cx:real->complex) ((real_of_num:num->real)1)]
      (x:complex) =
      (Cx:real->complex) ((real_of_num:num->real)1) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly]),2;
  !(x:complex).
      (poly:(complex)list->complex->complex)
      ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
      0)
      (x:complex) =
      (complex_pow:complex->num->complex)
      ((poly:(complex)list->complex->complex) (p:(complex)list)
      (x:complex))
      0 [4]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [poly_exp; complex_pow; POLY_MUL]),3;
  !(n:num).
      (!(x:complex).
           (poly:(complex)list->complex->complex)
           ((poly_exp:(complex)list->num->(complex)list)
            (p:(complex)list)
           (n:num))
           (x:complex) =
           (complex_pow:complex->num->complex)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex))
           (n:num))
      ==> (!(x:complex).
               (poly:(complex)list->complex->complex)
               ((poly_exp:(complex)list->num->(complex)list)
                (p:(complex)list)
               ((SUC:num->num) (n:num)))
               (x:complex) =
               (complex_pow:complex->num->complex)
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (x:complex))
               ((SUC:num->num) (n:num))) [5]
  proof
    let n be num;
    assume !(x:complex).
               (poly:(complex)list->complex->complex)
               ((poly_exp:(complex)list->num->(complex)list)
                (p:(complex)list)
               (n:num))
               (x:complex) =
               (complex_pow:complex->num->complex)
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (x:complex))
               (n:num) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [poly_exp; complex_pow; POLY_MUL]),6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

let POLY_ADD_RZERO = Miz3_inline.prove
 (`!p. poly (p ++ []) = poly p`,
  ("@binding:Complex/cpoly.ml:134:4:POLY_ADD_RZERO:0", {miz|!(p:(complex)list).
    (poly:(complex)list->complex->complex)
    ((poly_add:(complex)list->(complex)list->(complex)list)
     (p:(complex)list)
    []) =
    (poly:(complex)list->complex->complex) (p:(complex)list) [1] by REWRITE_TAC [FUN_EQ_THM; POLY_ADD; poly; COMPLEX_ADD_RID];
|miz}));;

let POLY_MUL_ASSOC = Miz3_inline.prove
 (`!p q r. poly (p ** (q ** r)) = poly ((p ** q) ** r)`,
  ("@binding:Complex/cpoly.ml:138:4:POLY_MUL_ASSOC:0", {miz|!(p:(complex)list) (q:(complex)list) (r:(complex)list).
    (poly:(complex)list->complex->complex)
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     (p:(complex)list)
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     (q:(complex)list)
    (r:(complex)list))) =
    (poly:(complex)list->complex->complex)
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     ((poly_mul:(complex)list->(complex)list->(complex)list)
      (p:(complex)list)
     (q:(complex)list))
    (r:(complex)list)) [1] by REWRITE_TAC [FUN_EQ_THM; POLY_MUL; COMPLEX_MUL_ASSOC];
|miz}));;

let POLY_EXP_ADD = Miz3_inline.prove
 (`!d n p. poly(p exp (n + d)) = poly(p exp n ** p exp d)`,
  ("@binding:Complex/cpoly.ml:142:4:POLY_EXP_ADD:0", {miz|!(d:num) (n:num) (p:(complex)list).
    (poly:(complex)list->complex->complex)
    ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
    ((n:num) + (d:num))) =
    (poly:(complex)list->complex->complex)
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
     (n:num))
    ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
    (d:num))) [1]
proof
  !(n:num) (p:(complex)list) (x:complex).
      (poly:(complex)list->complex->complex)
      ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
      (n:num))
      (x:complex) =
      (complex_mul:complex->complex->complex)
      ((poly:(complex)list->complex->complex)
       ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
       (n:num))
      (x:complex))
      ((complex_add:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)1))
      ((complex_mul:complex->complex->complex) (x:complex)
      ((Cx:real->complex) ((real_of_num:num->real)0)))) [2]
    by SIMPLE_COMPLEX_ARITH_TAC;
  !(n:num) (p:(complex)list) (x:complex).
      (poly:(complex)list->complex->complex)
      ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
      ((n:num) + 0))
      (x:complex) =
      (complex_mul:complex->complex->complex)
      ((poly:(complex)list->complex->complex)
       ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
       (n:num))
      (x:complex))
      ((poly:(complex)list->complex->complex)
       ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
       0)
      (x:complex)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [POLY_MUL; ADD_CLAUSES; poly_exp; poly]),2;
  !(d:num).
      (!(n:num) (p:(complex)list) (x:complex).
           (poly:(complex)list->complex->complex)
           ((poly_exp:(complex)list->num->(complex)list)
            (p:(complex)list)
           ((n:num) + (d:num)))
           (x:complex) =
           (complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex)
            ((poly_exp:(complex)list->num->(complex)list)
             (p:(complex)list)
            (n:num))
           (x:complex))
           ((poly:(complex)list->complex->complex)
            ((poly_exp:(complex)list->num->(complex)list)
             (p:(complex)list)
            (d:num))
           (x:complex)))
      ==> (!(n:num) (p:(complex)list) (x:complex).
               (poly:(complex)list->complex->complex)
               ((poly_exp:(complex)list->num->(complex)list)
                (p:(complex)list)
               ((n:num) + (SUC:num->num) (d:num)))
               (x:complex) =
               (complex_mul:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                ((poly_exp:(complex)list->num->(complex)list)
                 (p:(complex)list)
                (n:num))
               (x:complex))
               ((poly:(complex)list->complex->complex)
                ((poly_exp:(complex)list->num->(complex)list)
                 (p:(complex)list)
                ((SUC:num->num) (d:num)))
               (x:complex))) [4]
  proof
    let d be num;
    assume !(n:num) (p:(complex)list) (x:complex).
               (poly:(complex)list->complex->complex)
               ((poly_exp:(complex)list->num->(complex)list)
                (p:(complex)list)
               ((n:num) + (d:num)))
               (x:complex) =
               (complex_mul:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                ((poly_exp:(complex)list->num->(complex)list)
                 (p:(complex)list)
                (n:num))
               (x:complex))
               ((poly:(complex)list->complex->complex)
                ((poly_exp:(complex)list->num->(complex)list)
                 (p:(complex)list)
                (d:num))
               (x:complex)) [5];
    !(n:num) (p:(complex)list) (x:complex).
        (complex_mul:complex->complex->complex)
        ((poly:(complex)list->complex->complex) (p:(complex)list)
        (x:complex))
        ((complex_mul:complex->complex->complex)
         ((poly:(complex)list->complex->complex)
          ((poly_exp:(complex)list->num->(complex)list)
           (p:(complex)list)
          (n:num))
         (x:complex))
        ((poly:(complex)list->complex->complex)
         ((poly_exp:(complex)list->num->(complex)list)
          (p:(complex)list)
         (d:num))
        (x:complex))) =
        (complex_mul:complex->complex->complex)
        ((poly:(complex)list->complex->complex)
         ((poly_exp:(complex)list->num->(complex)list)
          (p:(complex)list)
         (n:num))
        (x:complex))
        ((complex_mul:complex->complex->complex)
         ((poly:(complex)list->complex->complex) (p:(complex)list)
         (x:complex))
        ((poly:(complex)list->complex->complex)
         ((poly_exp:(complex)list->num->(complex)list)
          (p:(complex)list)
         (d:num))
        (x:complex))) [6]
      by MIZ3_HOL_CONTEXT [""] (SIMPLE_COMPLEX_ARITH_TAC),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [POLY_MUL; ADD_CLAUSES; poly_exp; poly]),5,6;
  !(d:num) (n:num) (p:(complex)list) (x:complex).
      (poly:(complex)list->complex->complex)
      ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
      ((n:num) + (d:num)))
      (x:complex) =
      (complex_mul:complex->complex->complex)
      ((poly:(complex)list->complex->complex)
       ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
       (n:num))
      (x:complex))
      ((poly:(complex)list->complex->complex)
       ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
       (d:num))
      (x:complex)) [7] by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_MUL]),7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Key property that f(a) = 0 ==> (x - a) divides p(x). Very delicate!       *)
(* ------------------------------------------------------------------------- *)

let POLY_LINEAR_REM = Miz3_inline.prove
 (`!t h. ?q r. CONS h t = [r] ++ [--a; Cx(&1)] ** q`,
  ("@binding:Complex/cpoly.ml:152:4:POLY_LINEAR_REM:0", {miz|parameter a be complex;
!(t:(complex)list) (h:complex).
    ?(q:(complex)list) (r:complex).
        (CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list) =
        (poly_add:(complex)list->(complex)list->(complex)list)
        [(r:complex)]
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        (q:(complex)list)) [1]
proof
  !(h:complex).
      ?(q:(complex)list) (r:complex).
          [(h:complex)] =
          (poly_add:(complex)list->(complex)list->(complex)list)
          [(r:complex)]
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          (q:(complex)list)) [2]
  proof
    let h be complex;
    [(h:complex)] =
    (CONS:complex->(complex)list->(complex)list)
    ((complex_add:complex->complex->complex) (h:complex)
    ((HD:(complex)list->complex)
    [(Cx:real->complex) ((real_of_num:num->real)0)]))
    ((TL:(complex)list->(complex)list)
    [(Cx:real->complex) ((real_of_num:num->real)0)]) [3]
      by REWRITE_TAC [HD; TL; COMPLEX_ADD_RID];
    [(h:complex)] =
    (poly_add:(complex)list->(complex)list->(complex)list)
    [(h:complex)]
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     [(complex_neg:complex->complex) (a:complex);
      (Cx:real->complex) ((real_of_num:num->real)1)]
    []) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly_add; poly_mul; poly_cmul; NOT_CONS_NIL]),3;
    ?(r:complex).
        [(h:complex)] =
        (poly_add:(complex)list->(complex)list->(complex)list)
        [(r:complex)]
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        []) [5]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "h:complex")),4;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "[]:complex list")),5;
  !(h:complex) (t:(complex)list).
      (!(h:complex).
           ?(q:(complex)list) (r:complex).
               (CONS:complex->(complex)list->(complex)list) (h:complex)
               (t:(complex)list) =
               (poly_add:(complex)list->(complex)list->(complex)list)
               [(r:complex)]
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               (q:(complex)list)))
      ==> (!(h':complex).
               ?(q:(complex)list) (r:complex).
                   (CONS:complex->(complex)list->(complex)list)
                   (h':complex)
                   ((CONS:complex->(complex)list->(complex)list)
                    (h:complex)
                   (t:(complex)list)) =
                   (poly_add:(complex)list->(complex)list->(complex)list)
                   [(r:complex)]
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   (q:(complex)list))) [6]
  proof
    let h be complex;
    let t be (complex)list;
    assume !(h:complex).
               ?(q:(complex)list) (r:complex).
                   (CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                   (t:(complex)list) =
                   (poly_add:(complex)list->(complex)list->(complex)list)
                   [(r:complex)]
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   (q:(complex)list)) [7];
    !(k:complex).
        ?(q:(complex)list) (r:complex).
            (CONS:complex->(complex)list->(complex)list) (k:complex)
            ((CONS:complex->(complex)list->(complex)list) (h:complex)
            (t:(complex)list)) =
            (poly_add:(complex)list->(complex)list->(complex)list)
            [(r:complex)]
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            (q:(complex)list)) [8]
    proof
      let k be complex;
      !(r:complex) (q:(complex)list).
          (CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list) =
          (poly_add:(complex)list->(complex)list->(complex)list)
          [(r:complex)]
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          (q:(complex)list))
          ==> (?(q:(complex)list) (r:complex).
                   (CONS:complex->(complex)list->(complex)list)
                   (k:complex)
                   ((CONS:complex->(complex)list->(complex)list)
                    (h:complex)
                   (t:(complex)list)) =
                   (poly_add:(complex)list->(complex)list->(complex)list)
                   [(r:complex)]
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   (q:(complex)list))) [9]
      proof
        let r be complex;
        let q be (complex)list;
        assume (CONS:complex->(complex)list->(complex)list) (h:complex)
               (t:(complex)list) =
               (poly_add:(complex)list->(complex)list->(complex)list)
               [(r:complex)]
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               (q:(complex)list)) [10];
        (k:complex) =
        (complex_add:complex->complex->complex)
        ((complex_add:complex->complex->complex)
         ((complex_mul:complex->complex->complex) (r:complex)
         (a:complex))
        (k:complex))
        ((complex_add:complex->complex->complex)
         ((complex_mul:complex->complex->complex)
          ((complex_neg:complex->complex) (a:complex))
         (r:complex))
        ((Cx:real->complex) ((real_of_num:num->real)0))) [11]
          by MIZ3_HOL_CONTEXT [""] (SIMPLE_COMPLEX_ARITH_TAC),10;
        [(complex_add:complex->complex->complex) (r:complex)
         ((Cx:real->complex) ((real_of_num:num->real)0))] =
        [(complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)1))
         (r:complex)] [12]
          by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [COMPLEX_ADD_RID; COMPLEX_MUL_LID]),10;
        (poly_add:(complex)list->(complex)list->(complex)list)
        [(r:complex)]
        ((poly_add:(complex)list->(complex)list->(complex)list)
         ((poly_cmul:complex->(complex)list->(complex)list)
          ((complex_neg:complex->complex) (a:complex))
         [])
        ((CONS:complex->(complex)list->(complex)list)
         ((Cx:real->complex) ((real_of_num:num->real)0))
        ((poly_cmul:complex->(complex)list->(complex)list)
         ((Cx:real->complex) ((real_of_num:num->real)1))
        []))) =
        (poly_add:(complex)list->(complex)list->(complex)list)
        ((poly_cmul:complex->(complex)list->(complex)list)
         ((complex_neg:complex->complex) (a:complex))
        [])
        ((CONS:complex->(complex)list->(complex)list)
         ((complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)1))
         (r:complex))
        ((poly_cmul:complex->(complex)list->(complex)list)
         ((Cx:real->complex) ((real_of_num:num->real)1))
        [])) [13]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [POLY_ADD_CLAUSES; POLY_MUL_CLAUSES; poly_cmul]),10,12;
        !(h':complex) (t':(complex)list).
            (poly_add:(complex)list->(complex)list->(complex)list)
            [(r:complex)]
            ((poly_add:(complex)list->(complex)list->(complex)list)
             ((poly_cmul:complex->(complex)list->(complex)list)
              ((complex_neg:complex->complex) (a:complex))
             (t':(complex)list))
            ((CONS:complex->(complex)list->(complex)list)
             ((Cx:real->complex) ((real_of_num:num->real)0))
            ((poly_cmul:complex->(complex)list->(complex)list)
             ((Cx:real->complex) ((real_of_num:num->real)1))
            (t':(complex)list)))) =
            (poly_add:(complex)list->(complex)list->(complex)list)
            ((poly_cmul:complex->(complex)list->(complex)list)
             ((complex_neg:complex->complex) (a:complex))
            (t':(complex)list))
            ((CONS:complex->(complex)list->(complex)list)
             ((complex_mul:complex->complex->complex)
              ((Cx:real->complex) ((real_of_num:num->real)1))
             (r:complex))
            ((poly_cmul:complex->(complex)list->(complex)list)
             ((Cx:real->complex) ((real_of_num:num->real)1))
            (t':(complex)list)))
            ==> (poly_add:(complex)list->(complex)list->(complex)list)
                [(r:complex)]
                ((poly_add:(complex)list->(complex)list->(complex)list)
                 ((poly_cmul:complex->(complex)list->(complex)list)
                  ((complex_neg:complex->complex) (a:complex))
                 ((CONS:complex->(complex)list->(complex)list)
                  (h':complex)
                 (t':(complex)list)))
                ((CONS:complex->(complex)list->(complex)list)
                 ((Cx:real->complex) ((real_of_num:num->real)0))
                ((poly_cmul:complex->(complex)list->(complex)list)
                 ((Cx:real->complex) ((real_of_num:num->real)1))
                ((CONS:complex->(complex)list->(complex)list)
                 (h':complex)
                (t':(complex)list))))) =
                (poly_add:(complex)list->(complex)list->(complex)list)
                ((poly_cmul:complex->(complex)list->(complex)list)
                 ((complex_neg:complex->complex) (a:complex))
                ((CONS:complex->(complex)list->(complex)list)
                 (h':complex)
                (t':(complex)list)))
                ((CONS:complex->(complex)list->(complex)list)
                 ((complex_mul:complex->complex->complex)
                  ((Cx:real->complex) ((real_of_num:num->real)1))
                 (r:complex))
                ((poly_cmul:complex->(complex)list->(complex)list)
                 ((Cx:real->complex) ((real_of_num:num->real)1))
                ((CONS:complex->(complex)list->(complex)list)
                 (h':complex)
                (t':(complex)list)))) [14]
        proof
          let h' be complex;
          let t' be (complex)list;
          assume (poly_add:(complex)list->(complex)list->(complex)list)
                 [(r:complex)]
                 ((poly_add:(complex)list->(complex)list->(complex)list)
                  ((poly_cmul:complex->(complex)list->(complex)list)
                   ((complex_neg:complex->complex) (a:complex))
                  (t':(complex)list))
                 ((CONS:complex->(complex)list->(complex)list)
                  ((Cx:real->complex) ((real_of_num:num->real)0))
                 ((poly_cmul:complex->(complex)list->(complex)list)
                  ((Cx:real->complex) ((real_of_num:num->real)1))
                 (t':(complex)list)))) =
                 (poly_add:(complex)list->(complex)list->(complex)list)
                 ((poly_cmul:complex->(complex)list->(complex)list)
                  ((complex_neg:complex->complex) (a:complex))
                 (t':(complex)list))
                 ((CONS:complex->(complex)list->(complex)list)
                  ((complex_mul:complex->complex->complex)
                   ((Cx:real->complex) ((real_of_num:num->real)1))
                  (r:complex))
                 ((poly_cmul:complex->(complex)list->(complex)list)
                  ((Cx:real->complex) ((real_of_num:num->real)1))
                 (t':(complex)list))) [15];
          (CONS:complex->(complex)list->(complex)list)
          ((complex_add:complex->complex->complex) (r:complex)
          ((complex_mul:complex->complex->complex)
           ((complex_neg:complex->complex) (a:complex))
          (h':complex)))
          ((poly_add:(complex)list->(complex)list->(complex)list)
           ((poly_cmul:complex->(complex)list->(complex)list)
            ((complex_neg:complex->complex) (a:complex))
           (t':(complex)list))
          ((CONS:complex->(complex)list->(complex)list) (h':complex)
          ((poly_cmul:complex->(complex)list->(complex)list)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          (t':(complex)list)))) =
          (CONS:complex->(complex)list->(complex)list)
          ((complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex)
            ((complex_neg:complex->complex) (a:complex))
           (h':complex))
          (r:complex))
          ((poly_add:(complex)list->(complex)list->(complex)list)
           ((poly_cmul:complex->(complex)list->(complex)list)
            ((complex_neg:complex->complex) (a:complex))
           (t':(complex)list))
          ((CONS:complex->(complex)list->(complex)list) (h':complex)
          ((poly_cmul:complex->(complex)list->(complex)list)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          (t':(complex)list)))) [16]
            by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [COMPLEX_ADD_AC]),10,15;
          (CONS:complex->(complex)list->(complex)list)
          ((complex_add:complex->complex->complex) (r:complex)
          ((complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex)
            ((complex_neg:complex->complex) (a:complex))
           (h':complex))
          ((Cx:real->complex) ((real_of_num:num->real)0))))
          ((poly_add:(complex)list->(complex)list->(complex)list)
           ((poly_cmul:complex->(complex)list->(complex)list)
            ((complex_neg:complex->complex) (a:complex))
           (t':(complex)list))
          ((CONS:complex->(complex)list->(complex)list)
           ((complex_mul:complex->complex->complex)
            ((Cx:real->complex) ((real_of_num:num->real)1))
           (h':complex))
          ((poly_cmul:complex->(complex)list->(complex)list)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          (t':(complex)list)))) =
          (CONS:complex->(complex)list->(complex)list)
          ((complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex)
            ((complex_neg:complex->complex) (a:complex))
           (h':complex))
          ((complex_mul:complex->complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          (r:complex)))
          ((poly_add:(complex)list->(complex)list->(complex)list)
           ((poly_cmul:complex->(complex)list->(complex)list)
            ((complex_neg:complex->complex) (a:complex))
           (t':(complex)list))
          ((CONS:complex->(complex)list->(complex)list)
           ((complex_mul:complex->complex->complex)
            ((Cx:real->complex) ((real_of_num:num->real)1))
           (h':complex))
          ((poly_cmul:complex->(complex)list->(complex)list)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          (t':(complex)list)))) [17]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [COMPLEX_ADD_RID; COMPLEX_MUL_LID]),10,15,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [POLY_ADD_CLAUSES; POLY_MUL_CLAUSES; poly_cmul]),10,15,17;
        !(q:(complex)list).
            (poly_add:(complex)list->(complex)list->(complex)list)
            [(r:complex)]
            ((poly_add:(complex)list->(complex)list->(complex)list)
             ((poly_cmul:complex->(complex)list->(complex)list)
              ((complex_neg:complex->complex) (a:complex))
             (q:(complex)list))
            ((CONS:complex->(complex)list->(complex)list)
             ((Cx:real->complex) ((real_of_num:num->real)0))
            ((poly_cmul:complex->(complex)list->(complex)list)
             ((Cx:real->complex) ((real_of_num:num->real)1))
            (q:(complex)list)))) =
            (poly_add:(complex)list->(complex)list->(complex)list)
            ((poly_cmul:complex->(complex)list->(complex)list)
             ((complex_neg:complex->complex) (a:complex))
            (q:(complex)list))
            ((CONS:complex->(complex)list->(complex)list)
             ((complex_mul:complex->complex->complex)
              ((Cx:real->complex) ((real_of_num:num->real)1))
             (r:complex))
            ((poly_cmul:complex->(complex)list->(complex)list)
             ((Cx:real->complex) ((real_of_num:num->real)1))
            (q:(complex)list))) [18]
          by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),10,13,14;
        (poly_add:(complex)list->(complex)list->(complex)list)
        [(r:complex)]
        ((poly_add:(complex)list->(complex)list->(complex)list)
         ((poly_cmul:complex->(complex)list->(complex)list)
          ((complex_neg:complex->complex) (a:complex))
         (q:(complex)list))
        ((CONS:complex->(complex)list->(complex)list)
         ((Cx:real->complex) ((real_of_num:num->real)0))
        ((poly_cmul:complex->(complex)list->(complex)list)
         ((Cx:real->complex) ((real_of_num:num->real)1))
        (q:(complex)list)))) =
        (poly_add:(complex)list->(complex)list->(complex)list)
        ((poly_cmul:complex->(complex)list->(complex)list)
         ((complex_neg:complex->complex) (a:complex))
        (q:(complex)list))
        ((CONS:complex->(complex)list->(complex)list)
         ((complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)1))
         (r:complex))
        ((poly_cmul:complex->(complex)list->(complex)list)
         ((Cx:real->complex) ((real_of_num:num->real)1))
        (q:(complex)list))) [19]
          by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "q:complex list"), (parse_term "q:complex list"))),10,18;
        (k:complex) =
        (complex_add:complex->complex->complex)
        ((complex_add:complex->complex->complex)
         ((complex_mul:complex->complex->complex) (r:complex)
         (a:complex))
        (k:complex))
        ((complex_add:complex->complex->complex)
         ((complex_mul:complex->complex->complex)
          ((complex_neg:complex->complex) (a:complex))
         (r:complex))
        ((Cx:real->complex) ((real_of_num:num->real)0))) /\
        (poly_add:(complex)list->(complex)list->(complex)list)
        [(r:complex)]
        ((poly_add:(complex)list->(complex)list->(complex)list)
         ((poly_cmul:complex->(complex)list->(complex)list)
          ((complex_neg:complex->complex) (a:complex))
         (q:(complex)list))
        ((CONS:complex->(complex)list->(complex)list)
         ((Cx:real->complex) ((real_of_num:num->real)0))
        ((poly_cmul:complex->(complex)list->(complex)list)
         ((Cx:real->complex) ((real_of_num:num->real)1))
        (q:(complex)list)))) =
        (poly_add:(complex)list->(complex)list->(complex)list)
        ((poly_cmul:complex->(complex)list->(complex)list)
         ((complex_neg:complex->complex) (a:complex))
        (q:(complex)list))
        ((CONS:complex->(complex)list->(complex)list)
         ((complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)1))
         (r:complex))
        ((poly_cmul:complex->(complex)list->(complex)list)
         ((Cx:real->complex) ((real_of_num:num->real)1))
        (q:(complex)list))) [20]
          by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),10,11,19;
        (CONS:complex->(complex)list->(complex)list) (k:complex)
        ((poly_add:(complex)list->(complex)list->(complex)list)
         [(r:complex)]
        ((poly_add:(complex)list->(complex)list->(complex)list)
         ((poly_cmul:complex->(complex)list->(complex)list)
          ((complex_neg:complex->complex) (a:complex))
         (q:(complex)list))
        ((CONS:complex->(complex)list->(complex)list)
         ((Cx:real->complex) ((real_of_num:num->real)0))
        ((poly_cmul:complex->(complex)list->(complex)list)
         ((Cx:real->complex) ((real_of_num:num->real)1))
        (q:(complex)list))))) =
        (CONS:complex->(complex)list->(complex)list)
        ((complex_add:complex->complex->complex)
         ((complex_add:complex->complex->complex)
          ((complex_mul:complex->complex->complex) (r:complex)
          (a:complex))
         (k:complex))
        ((complex_add:complex->complex->complex)
         ((complex_mul:complex->complex->complex)
          ((complex_neg:complex->complex) (a:complex))
         (r:complex))
        ((Cx:real->complex) ((real_of_num:num->real)0))))
        ((poly_add:(complex)list->(complex)list->(complex)list)
         ((poly_cmul:complex->(complex)list->(complex)list)
          ((complex_neg:complex->complex) (a:complex))
         (q:(complex)list))
        ((CONS:complex->(complex)list->(complex)list)
         ((complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)1))
         (r:complex))
        ((poly_cmul:complex->(complex)list->(complex)list)
         ((Cx:real->complex) ((real_of_num:num->real)1))
        (q:(complex)list)))) [21]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONS_11]),10,20;
        (CONS:complex->(complex)list->(complex)list) (k:complex)
        ((CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list)) =
        (poly_add:(complex)list->(complex)list->(complex)list)
        [(complex_add:complex->complex->complex)
         ((complex_mul:complex->complex->complex) (r:complex)
         (a:complex))
         (k:complex)]
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        ((CONS:complex->(complex)list->(complex)list) (r:complex)
        (q:(complex)list))) [22]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [POLY_ADD_CLAUSES; POLY_MUL_CLAUSES; poly_cmul]),10,21;
        ?(r':complex).
            (CONS:complex->(complex)list->(complex)list) (k:complex)
            ((CONS:complex->(complex)list->(complex)list) (h:complex)
            (t:(complex)list)) =
            (poly_add:(complex)list->(complex)list->(complex)list)
            [(r':complex)]
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            ((CONS:complex->(complex)list->(complex)list) (r:complex)
            (q:(complex)list))) [23]
          by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "(complex_add:complex->complex->complex)\n((complex_mul:complex->complex->complex) (r:complex) (a:complex))\n(k:complex)")),10,22;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "CONS (r:complex) q")),10,23;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) STRIP_ASSUME_TAC (SPEC (parse_term "h:complex")))),7,9;
    !(h':complex).
        ?(q:(complex)list) (r:complex).
            (CONS:complex->(complex)list->(complex)list) (h':complex)
            ((CONS:complex->(complex)list->(complex)list) (h:complex)
            (t:(complex)list)) =
            (poly_add:(complex)list->(complex)list->(complex)list)
            [(r:complex)]
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            (q:(complex)list)) [24]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "k:complex")),7,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),7,24;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,6;
|miz}));;

let POLY_LINEAR_DIVIDES = Miz3_inline.prove
 (`!a p. (poly p a = Cx(&0)) <=> (p = []) \/ ?q. p = [--a; Cx(&1)] ** q`,
  ("@binding:Complex/cpoly.ml:171:4:POLY_LINEAR_DIVIDES:0", {miz|!(a:complex) (p:(complex)list).
    ((poly:(complex)list->complex->complex) (p:(complex)list)
     (a:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0)) =
    ((p:(complex)list) = [] \/
     (?(q:(complex)list).
          (p:(complex)list) =
          (poly_mul:(complex)list->(complex)list->(complex)list)
          [(complex_neg:complex->complex) (a:complex);
           (Cx:real->complex) ((real_of_num:num->real)1)]
          (q:(complex)list))) [1]
proof
  let a be complex;
  ((((=) :bool->bool->bool)
    ((((=) :complex->complex->bool)
      (((poly :(complex)list->complex->complex) (NIL :(complex)list))
       (a :complex)))
     ((Cx :real->complex)
      ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))
   ((((\/) :bool->bool->bool)
     ((((=) :(complex)list->(complex)list->bool) (NIL :(complex)list))
      (NIL :(complex)list)))
    (((?) :((complex)list->bool)->bool)
     (\(q :(complex)list).
      ((((=) :(complex)list->(complex)list->bool) (NIL :(complex)list))
       (((poly_mul :(complex)list->(complex)list->(complex)list)
         (((CONS :complex->(complex)list->(complex)list)
           ((complex_neg :complex->complex) (a :complex)))
          (((CONS :complex->(complex)list->(complex)list)
            ((Cx :real->complex)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           (NIL :(complex)list)))) (q :(complex)list))))))) [2]
    by REWRITE_TAC [poly];
  !(h:complex) (t:(complex)list).
      ((poly:(complex)list->complex->complex) (t:(complex)list)
       (a:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)) =
      ((t:(complex)list) = [] \/
       (?(q:(complex)list).
            (t:(complex)list) =
            (poly_mul:(complex)list->(complex)list->(complex)list)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
            (q:(complex)list)))
      ==> ((poly:(complex)list->complex->complex)
           ((CONS:complex->(complex)list->(complex)list) (h:complex)
           (t:(complex)list))
           (a:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)) =
          ((CONS:complex->(complex)list->(complex)list) (h:complex)
           (t:(complex)list) =
           [] \/
           (?(q:(complex)list).
                (CONS:complex->(complex)list->(complex)list)
                (h:complex)
                (t:(complex)list) =
                (poly_mul:(complex)list->(complex)list->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
                (q:(complex)list))) [3]
  proof
    let h be complex;
    let t be (complex)list;
    assume ((poly:(complex)list->complex->complex) (t:(complex)list)
            (a:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)) =
           ((t:(complex)list) = [] \/
            (?(q:(complex)list).
                 (t:(complex)list) =
                 (poly_mul:(complex)list->(complex)list->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                 (q:(complex)list))) [4];
    (poly:(complex)list->complex->complex)
    ((CONS:complex->(complex)list->(complex)list) (h:complex)
    (t:(complex)list))
    (a:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0)
    ==> (CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list) =
        [] \/
        (?(q:(complex)list).
             (CONS:complex->(complex)list->(complex)list) (h:complex)
             (t:(complex)list) =
             (poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
             (q:(complex)list)) [5]
    proof
      assume (poly:(complex)list->complex->complex)
             ((CONS:complex->(complex)list->(complex)list) (h:complex)
             (t:(complex)list))
             (a:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0) [6];
      !(r:complex) (q:(complex)list).
          (CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list) =
          (poly_add:(complex)list->(complex)list->(complex)list)
          [(r:complex)]
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          (q:(complex)list))
          ==> (?(q:(complex)list).
                   (CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                   (t:(complex)list) =
                   (poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                   (q:(complex)list)) [7]
      proof
        let r be complex;
        let q be (complex)list;
        assume (CONS:complex->(complex)list->(complex)list) (h:complex)
               (t:(complex)list) =
               (poly_add:(complex)list->(complex)list->(complex)list)
               [(r:complex)]
               ((poly_mul:(complex)list->(complex)list->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
               (q:(complex)list)) [8];
        (complex_add:complex->complex->complex) (r:complex)
        ((complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)0))
        ((poly:(complex)list->complex->complex) (q:(complex)list)
        (a:complex))) =
        (Cx:real->complex) ((real_of_num:num->real)0)
        ==> (r:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (SIMPLE_COMPLEX_ARITH_TAC),4,8;
        (complex_add:complex->complex->complex) (r:complex)
        ((complex_mul:complex->complex->complex)
         ((complex_add:complex->complex->complex)
          ((complex_neg:complex->complex) (a:complex))
         (a:complex))
        ((poly:(complex)list->complex->complex) (q:(complex)list)
        (a:complex))) =
        (Cx:real->complex) ((real_of_num:num->real)0)
        ==> (r:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [COMPLEX_ADD_LINV]),4,8,9;
        (complex_add:complex->complex->complex)
        ((poly:(complex)list->complex->complex) [(r:complex)]
        (a:complex))
        ((complex_mul:complex->complex->complex)
         ((poly:(complex)list->complex->complex)
          [(complex_neg:complex->complex) (a:complex);
           (Cx:real->complex) ((real_of_num:num->real)1)]
         (a:complex))
        ((poly:(complex)list->complex->complex) (q:(complex)list)
        (a:complex))) =
        (Cx:real->complex) ((real_of_num:num->real)0)
        ==> (r:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [poly; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; COMPLEX_MUL_RID]),4,8,10;
        (poly:(complex)list->complex->complex)
        ((poly_add:(complex)list->(complex)list->(complex)list)
         [(r:complex)]
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        (q:(complex)list)))
        (a:complex) =
        (Cx:real->complex) ((real_of_num:num->real)0)
        ==> (r:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [POLY_ADD; POLY_MUL]),4,8,11;
        (poly:(complex)list->complex->complex)
        ((CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list))
        (a:complex) =
        (Cx:real->complex) ((real_of_num:num->real)0)
        ==> (r:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,8,12;
        (r:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "poly (CONS h t) a = Cx(&0)")),4,6,8,13;
        (CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list) =
        (poly_add:(complex)list->(complex)list->(complex)list)
        [(Cx:real->complex) ((real_of_num:num->real)0)]
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        (q:(complex)list))
        ==> (poly_add:(complex)list->(complex)list->(complex)list)
            [(Cx:real->complex) ((real_of_num:num->real)0)]
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            (q:(complex)list)) =
            (poly_mul:(complex)list->(complex)list->(complex)list)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
            (q:(complex)list) [15]
        proof
          assume (CONS:complex->(complex)list->(complex)list)
                 (h:complex)
                 (t:(complex)list) =
                 (poly_add:(complex)list->(complex)list->(complex)list)
                 [(Cx:real->complex) ((real_of_num:num->real)0)]
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 (q:(complex)list)) [16];
          (poly_add:(complex)list->(complex)list->(complex)list)
          [(Cx:real->complex) ((real_of_num:num->real)0)]
          ((poly_add:(complex)list->(complex)list->(complex)list)
           ((poly_cmul:complex->(complex)list->(complex)list)
            ((complex_neg:complex->complex) (a:complex))
           [])
          ((CONS:complex->(complex)list->(complex)list)
           ((Cx:real->complex) ((real_of_num:num->real)0))
          ((poly_cmul:complex->(complex)list->(complex)list)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          []))) =
          (poly_add:(complex)list->(complex)list->(complex)list)
          ((poly_cmul:complex->(complex)list->(complex)list)
           ((complex_neg:complex->complex) (a:complex))
          [])
          ((CONS:complex->(complex)list->(complex)list)
           ((Cx:real->complex) ((real_of_num:num->real)0))
          ((poly_cmul:complex->(complex)list->(complex)list)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          [])) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [poly_cmul; poly_add; NOT_CONS_NIL; HD; TL; COMPLEX_ADD_LID]),4,6,16;
          !(h':complex) (t':(complex)list).
              (poly_add:(complex)list->(complex)list->(complex)list)
              [(Cx:real->complex) ((real_of_num:num->real)0)]
              ((poly_add:(complex)list->(complex)list->(complex)list)
               ((poly_cmul:complex->(complex)list->(complex)list)
                ((complex_neg:complex->complex) (a:complex))
               (t':(complex)list))
              ((CONS:complex->(complex)list->(complex)list)
               ((Cx:real->complex) ((real_of_num:num->real)0))
              ((poly_cmul:complex->(complex)list->(complex)list)
               ((Cx:real->complex) ((real_of_num:num->real)1))
              (t':(complex)list)))) =
              (poly_add:(complex)list->(complex)list->(complex)list)
              ((poly_cmul:complex->(complex)list->(complex)list)
               ((complex_neg:complex->complex) (a:complex))
              (t':(complex)list))
              ((CONS:complex->(complex)list->(complex)list)
               ((Cx:real->complex) ((real_of_num:num->real)0))
              ((poly_cmul:complex->(complex)list->(complex)list)
               ((Cx:real->complex) ((real_of_num:num->real)1))
              (t':(complex)list)))
              ==> (poly_add:(complex)list->(complex)list->(complex)list)
                  [(Cx:real->complex) ((real_of_num:num->real)0)]
                  ((poly_add:(complex)list->(complex)list->(complex)list)
                   ((poly_cmul:complex->(complex)list->(complex)list)
                    ((complex_neg:complex->complex) (a:complex))
                   ((CONS:complex->(complex)list->(complex)list)
                    (h':complex)
                   (t':(complex)list)))
                  ((CONS:complex->(complex)list->(complex)list)
                   ((Cx:real->complex) ((real_of_num:num->real)0))
                  ((poly_cmul:complex->(complex)list->(complex)list)
                   ((Cx:real->complex) ((real_of_num:num->real)1))
                  ((CONS:complex->(complex)list->(complex)list)
                   (h':complex)
                  (t':(complex)list))))) =
                  (poly_add:(complex)list->(complex)list->(complex)list)
                  ((poly_cmul:complex->(complex)list->(complex)list)
                   ((complex_neg:complex->complex) (a:complex))
                  ((CONS:complex->(complex)list->(complex)list)
                   (h':complex)
                  (t':(complex)list)))
                  ((CONS:complex->(complex)list->(complex)list)
                   ((Cx:real->complex) ((real_of_num:num->real)0))
                  ((poly_cmul:complex->(complex)list->(complex)list)
                   ((Cx:real->complex) ((real_of_num:num->real)1))
                  ((CONS:complex->(complex)list->(complex)list)
                   (h':complex)
                  (t':(complex)list)))) [18]
          proof
            let h' be complex;
            let t' be (complex)list;
            assume (poly_add:(complex)list->(complex)list->(complex)list)
                   [(Cx:real->complex) ((real_of_num:num->real)0)]
                   ((poly_add:(complex)list->(complex)list->(complex)list)
                    ((poly_cmul:complex->(complex)list->(complex)list)
                     ((complex_neg:complex->complex) (a:complex))
                    (t':(complex)list))
                   ((CONS:complex->(complex)list->(complex)list)
                    ((Cx:real->complex) ((real_of_num:num->real)0))
                   ((poly_cmul:complex->(complex)list->(complex)list)
                    ((Cx:real->complex) ((real_of_num:num->real)1))
                   (t':(complex)list)))) =
                   (poly_add:(complex)list->(complex)list->(complex)list)
                   ((poly_cmul:complex->(complex)list->(complex)list)
                    ((complex_neg:complex->complex) (a:complex))
                   (t':(complex)list))
                   ((CONS:complex->(complex)list->(complex)list)
                    ((Cx:real->complex) ((real_of_num:num->real)0))
                   ((poly_cmul:complex->(complex)list->(complex)list)
                    ((Cx:real->complex) ((real_of_num:num->real)1))
                   (t':(complex)list))) [19];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [poly_cmul; poly_add; NOT_CONS_NIL; HD; TL; COMPLEX_ADD_LID]),4,6,16,19;
          !(q:(complex)list).
              (poly_add:(complex)list->(complex)list->(complex)list)
              [(Cx:real->complex) ((real_of_num:num->real)0)]
              ((poly_add:(complex)list->(complex)list->(complex)list)
               ((poly_cmul:complex->(complex)list->(complex)list)
                ((complex_neg:complex->complex) (a:complex))
               (q:(complex)list))
              ((CONS:complex->(complex)list->(complex)list)
               ((Cx:real->complex) ((real_of_num:num->real)0))
              ((poly_cmul:complex->(complex)list->(complex)list)
               ((Cx:real->complex) ((real_of_num:num->real)1))
              (q:(complex)list)))) =
              (poly_add:(complex)list->(complex)list->(complex)list)
              ((poly_cmul:complex->(complex)list->(complex)list)
               ((complex_neg:complex->complex) (a:complex))
              (q:(complex)list))
              ((CONS:complex->(complex)list->(complex)list)
               ((Cx:real->complex) ((real_of_num:num->real)0))
              ((poly_cmul:complex->(complex)list->(complex)list)
               ((Cx:real->complex) ((real_of_num:num->real)1))
              (q:(complex)list))) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),4,6,16,17,18;
          (poly_add:(complex)list->(complex)list->(complex)list)
          [(Cx:real->complex) ((real_of_num:num->real)0)]
          ((poly_add:(complex)list->(complex)list->(complex)list)
           ((poly_cmul:complex->(complex)list->(complex)list)
            ((complex_neg:complex->complex) (a:complex))
           (q:(complex)list))
          ((CONS:complex->(complex)list->(complex)list)
           ((Cx:real->complex) ((real_of_num:num->real)0))
          ((poly_cmul:complex->(complex)list->(complex)list)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          (q:(complex)list)))) =
          (poly_add:(complex)list->(complex)list->(complex)list)
          ((poly_cmul:complex->(complex)list->(complex)list)
           ((complex_neg:complex->complex) (a:complex))
          (q:(complex)list))
          ((CONS:complex->(complex)list->(complex)list)
           ((Cx:real->complex) ((real_of_num:num->real)0))
          ((poly_cmul:complex->(complex)list->(complex)list)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          (q:(complex)list))) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "q:complex list"), (parse_term "q:complex list"))),4,6,16,20;
          (poly_add:(complex)list->(complex)list->(complex)list)
          [(Cx:real->complex) ((real_of_num:num->real)0)]
          (if [(Cx:real->complex) ((real_of_num:num->real)1)] = []
           then (poly_cmul:complex->(complex)list->(complex)list)
                ((complex_neg:complex->complex) (a:complex))
                (q:(complex)list)
           else (poly_add:(complex)list->(complex)list->(complex)list)
                ((poly_cmul:complex->(complex)list->(complex)list)
                 ((complex_neg:complex->complex) (a:complex))
                (q:(complex)list))
                ((CONS:complex->(complex)list->(complex)list)
                 ((Cx:real->complex) ((real_of_num:num->real)0))
                ((poly_cmul:complex->(complex)list->(complex)list)
                 ((Cx:real->complex) ((real_of_num:num->real)1))
                (q:(complex)list)))) =
          (if [(Cx:real->complex) ((real_of_num:num->real)1)] = []
           then (poly_cmul:complex->(complex)list->(complex)list)
                ((complex_neg:complex->complex) (a:complex))
                (q:(complex)list)
           else (poly_add:(complex)list->(complex)list->(complex)list)
                ((poly_cmul:complex->(complex)list->(complex)list)
                 ((complex_neg:complex->complex) (a:complex))
                (q:(complex)list))
                ((CONS:complex->(complex)list->(complex)list)
                 ((Cx:real->complex) ((real_of_num:num->real)0))
                ((poly_cmul:complex->(complex)list->(complex)list)
                 ((Cx:real->complex) ((real_of_num:num->real)1))
                (q:(complex)list)))) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_CONS_NIL]),4,6,16,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [poly_mul]),4,6,16,22;
        (poly_add:(complex)list->(complex)list->(complex)list)
        [(r:complex)]
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        (q:(complex)list)) =
        (poly_mul:(complex)list->(complex)list->(complex)list)
        [(complex_neg:complex->complex) (a:complex);
         (Cx:real->complex) ((real_of_num:num->real)1)]
        (q:(complex)list) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "r = Cx(&0)") SUBST_ALL_TAC),4,6,8,14,15;
        (CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list) =
        (poly_mul:(complex)list->(complex)list->(complex)list)
        [(complex_neg:complex->complex) (a:complex);
         (Cx:real->complex) ((real_of_num:num->real)1)]
        (q:(complex)list) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,8,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "q:complex list")),4,6,8,24;
      ?(q:(complex)list).
          (CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list) =
          (poly_mul:(complex)list->(complex)list->(complex)list)
          [(complex_neg:complex->complex) (a:complex);
           (Cx:real->complex) ((real_of_num:num->real)1)]
          (q:(complex)list) [25]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_ASSUME_TAC (SPEC_ALL POLY_LINEAR_REM)),4,6,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ2_TAC),4,6,25;
    (CONS:complex->(complex)list->(complex)list) (h:complex)
    (t:(complex)list) =
    []
    ==> (poly:(complex)list->complex->complex)
        ((CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list))
        (a:complex) =
        (Cx:real->complex) ((real_of_num:num->real)0) [26]
    proof
      assume (CONS:complex->(complex)list->(complex)list) (h:complex)
             (t:(complex)list) =
             [] [27];
      (poly:(complex)list->complex->complex) [] (a:complex) =
      (Cx:real->complex) ((real_of_num:num->real)0) [28]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [poly]),4,27;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,27,28;
    !(q:(complex)list).
        (CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list) =
        (poly_mul:(complex)list->(complex)list->(complex)list)
        [(complex_neg:complex->complex) (a:complex);
         (Cx:real->complex) ((real_of_num:num->real)1)]
        (q:(complex)list)
        ==> (poly:(complex)list->complex->complex)
            ((CONS:complex->(complex)list->(complex)list) (h:complex)
            (t:(complex)list))
            (a:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0) [29]
    proof
      let q be (complex)list;
      assume (CONS:complex->(complex)list->(complex)list) (h:complex)
             (t:(complex)list) =
             (poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
             (q:(complex)list) [30];
      (complex_mul:complex->complex->complex)
      ((Cx:real->complex) ((real_of_num:num->real)0))
      ((poly:(complex)list->complex->complex) (q:(complex)list)
      (a:complex)) =
      (Cx:real->complex) ((real_of_num:num->real)0) [31]
        by MIZ3_HOL_CONTEXT [""; ""] (SIMPLE_COMPLEX_ARITH_TAC),4,30;
      (complex_mul:complex->complex->complex)
      ((complex_add:complex->complex->complex)
       ((complex_neg:complex->complex) (a:complex))
      (a:complex))
      ((poly:(complex)list->complex->complex) (q:(complex)list)
      (a:complex)) =
      (Cx:real->complex) ((real_of_num:num->real)0) [32]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [COMPLEX_ADD_LINV]),4,30,31;
      (complex_mul:complex->complex->complex)
      ((complex_add:complex->complex->complex)
       ((complex_neg:complex->complex) (a:complex))
      ((complex_mul:complex->complex->complex) (a:complex)
      ((complex_add:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)1))
      ((complex_mul:complex->complex->complex) (a:complex)
      ((Cx:real->complex) ((real_of_num:num->real)0))))))
      ((poly:(complex)list->complex->complex) (q:(complex)list)
      (a:complex)) =
      (Cx:real->complex) ((real_of_num:num->real)0) [33]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [poly; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; COMPLEX_MUL_RID]),4,30,32;
      (complex_mul:complex->complex->complex)
      ((poly:(complex)list->complex->complex)
       [(complex_neg:complex->complex) (a:complex);
        (Cx:real->complex) ((real_of_num:num->real)1)]
      (a:complex))
      ((poly:(complex)list->complex->complex) (q:(complex)list)
      (a:complex)) =
      (Cx:real->complex) ((real_of_num:num->real)0) [34]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [poly]),4,30,33;
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       [(complex_neg:complex->complex) (a:complex);
        (Cx:real->complex) ((real_of_num:num->real)1)]
      (q:(complex)list))
      (a:complex) =
      (Cx:real->complex) ((real_of_num:num->real)0) [35]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [POLY_MUL]),4,30,34;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,30,35;
    (CONS:complex->(complex)list->(complex)list) (h:complex)
    (t:(complex)list) =
    [] \/
    (?(q:(complex)list).
         (CONS:complex->(complex)list->(complex)list) (h:complex)
         (t:(complex)list) =
         (poly_mul:(complex)list->(complex)list->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
         (q:(complex)list))
    ==> (poly:(complex)list->complex->complex)
        ((CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list))
        (a:complex) =
        (Cx:real->complex) ((real_of_num:num->real)0) [36]
      by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),4,26,29;
    ((poly:(complex)list->complex->complex)
     ((CONS:complex->(complex)list->(complex)list) (h:complex)
     (t:(complex)list))
     (a:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0)) =
    ((CONS:complex->(complex)list->(complex)list) (h:complex)
     (t:(complex)list) =
     [] \/
     (?(q:(complex)list).
          (CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list) =
          (poly_mul:(complex)list->(complex)list->(complex)list)
          [(complex_neg:complex->complex) (a:complex);
           (Cx:real->complex) ((real_of_num:num->real)1)]
          (q:(complex)list))) [37]
      by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),4,5,36;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),4,37;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Thanks to the finesse of the above, we can use length rather than degree. *)
(* ------------------------------------------------------------------------- *)

let POLY_LENGTH_MUL = Miz3_inline.prove
 (`!q. LENGTH([--a; Cx(&1)] ** q) = SUC(LENGTH q)`,
  ("@binding:Complex/cpoly.ml:200:4:POLY_LENGTH_MUL:0", {miz|parameter a be complex;
!(q:(complex)list).
    (LENGTH:(complex)list->num)
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     [(complex_neg:complex->complex) (a:complex);
      (Cx:real->complex) ((real_of_num:num->real)1)]
    (q:(complex)list)) =
    (SUC:num->num) ((LENGTH:(complex)list->num) (q:(complex)list)) [1] by exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!(p:(complex)list) (h:complex) (k:complex) (a:complex).\\n    (LENGTH:(complex)list->num)\\n    ((poly_add:(complex)list->(complex)list->(complex)list)\\n     ((poly_cmul:complex->(complex)list->(complex)list) (k:complex)\\n     (p:(complex)list))\\n    ((CONS:complex->(complex)list->(complex)list) (h:complex)\\n    ((poly_cmul:complex->(complex)list->(complex)list) (a:complex)\\n    (p:(complex)list)))) =\\n    (SUC:num->num) ((LENGTH:(complex)list->num) (p:(complex)list))\"),\n      (then_ LIST_INDUCT_TAC\n         (ASM_REWRITE_TAC [poly_cmul; POLY_ADD_CLAUSES; LENGTH]))) in\nREWRITE_TAC [poly_mul; NOT_CONS_NIL; lemma]";
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Thus a nontrivial polynomial of degree n has no more than n roots.        *)
(* ------------------------------------------------------------------------- *)

let POLY_ROOTS_INDEX_LEMMA = Miz3_inline.prove
 (`!n. !p. ~(poly p = poly []) /\ (LENGTH p = n)
           ==> ?i. !x. (poly p x = Cx(&0)) ==> ?m. m <= n /\ (x = i m)`,
  ("@binding:Complex/cpoly.ml:212:4:POLY_ROOTS_INDEX_LEMMA:0", {miz|!(n:num) (p:(complex)list).
    ~((poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) []) /\
    (LENGTH:(complex)list->num) (p:(complex)list) = (n:num)
    ==> (?(i:num->complex).
             !(x:complex).
                 (poly:(complex)list->complex->complex)
                 (p:(complex)list)
                 (x:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)
                 ==> (?(m:num).
                          (m:num) <= (n:num) /\
                          (x:complex) = (i:num->complex) (m:num))) [1]
proof
  !(p:(complex)list).
      ~((poly:(complex)list->complex->complex) (p:(complex)list) =
        (poly:(complex)list->complex->complex) []) /\
      (p:(complex)list) = []
      ==> (?(i:num->complex).
               !(x:complex).
                   (poly:(complex)list->complex->complex)
                   (p:(complex)list)
                   (x:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)
                   ==> (?(m:num).
                            (m:num) <= 0 /\
                            (x:complex) = (i:num->complex) (m:num))) [2]
    by MESON_TAC [];
  !(p:(complex)list).
      ~((poly:(complex)list->complex->complex) (p:(complex)list) =
        (poly:(complex)list->complex->complex) []) /\
      (LENGTH:(complex)list->num) (p:(complex)list) = 0
      ==> (?(i:num->complex).
               !(x:complex).
                   (poly:(complex)list->complex->complex)
                   (p:(complex)list)
                   (x:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)
                   ==> (?(m:num).
                            (m:num) <= 0 /\
                            (x:complex) = (i:num->complex) (m:num))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LENGTH_EQ_NIL]),2;
  !(n:num).
      (!(p:(complex)list).
           ~((poly:(complex)list->complex->complex) (p:(complex)list) =
             (poly:(complex)list->complex->complex) []) /\
           (LENGTH:(complex)list->num) (p:(complex)list) = (n:num)
           ==> (?(i:num->complex).
                    !(x:complex).
                        (poly:(complex)list->complex->complex)
                        (p:(complex)list)
                        (x:complex) =
                        (Cx:real->complex) ((real_of_num:num->real)0)
                        ==> (?(m:num).
                                 (m:num) <= (n:num) /\
                                 (x:complex) = (i:num->complex) (m:num))))
      ==> (!(p:(complex)list).
               ~((poly:(complex)list->complex->complex)
                 (p:(complex)list) =
                 (poly:(complex)list->complex->complex) []) /\
               (LENGTH:(complex)list->num) (p:(complex)list) =
               (SUC:num->num) (n:num)
               ==> (?(i:num->complex).
                        !(x:complex).
                            (poly:(complex)list->complex->complex)
                            (p:(complex)list)
                            (x:complex) =
                            (Cx:real->complex)
                            ((real_of_num:num->real)0)
                            ==> (?(m:num).
                                     (m:num) <= (SUC:num->num) (n:num) /\
                                     (x:complex) =
                                     (i:num->complex) (m:num)))) [4]
  proof
    let n be num;
    assume !(p:(complex)list).
               ~((poly:(complex)list->complex->complex)
                 (p:(complex)list) =
                 (poly:(complex)list->complex->complex) []) /\
               (LENGTH:(complex)list->num) (p:(complex)list) = (n:num)
               ==> (?(i:num->complex).
                        !(x:complex).
                            (poly:(complex)list->complex->complex)
                            (p:(complex)list)
                            (x:complex) =
                            (Cx:real->complex)
                            ((real_of_num:num->real)0)
                            ==> (?(m:num).
                                     (m:num) <= (n:num) /\
                                     (x:complex) =
                                     (i:num->complex) (m:num))) [5];
    !(p:(complex)list).
        (LENGTH:(complex)list->num) (p:(complex)list) =
        (SUC:num->num) (n:num)
        ==> ~((poly:(complex)list->complex->complex) (p:(complex)list) =
              (poly:(complex)list->complex->complex) [])
        ==> (?(i:num->complex).
                 !(x:complex).
                     (poly:(complex)list->complex->complex)
                     (p:(complex)list)
                     (x:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)
                     ==> (?(m:num).
                              (m:num) <= (SUC:num->num) (n:num) /\
                              (x:complex) = (i:num->complex) (m:num))) [6]
    proof
      let p be (complex)list;
      assume (LENGTH:(complex)list->num) (p:(complex)list) =
             (SUC:num->num) (n:num) [7];
      assume ~((poly:(complex)list->complex->complex) (p:(complex)list) =
               (poly:(complex)list->complex->complex) []) [8];
      (?(a:complex).
           (poly:(complex)list->complex->complex) (p:(complex)list)
           (a:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (?(i:num->complex).
               !(x:complex).
                   (poly:(complex)list->complex->complex)
                   (p:(complex)list)
                   (x:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)
                   ==> (?(m:num).
                            (m:num) <= (SUC:num->num) (n:num) /\
                            (x:complex) = (i:num->complex) (m:num))) [9]
      proof
        assume ?(a:complex).
                   (poly:(complex)list->complex->complex)
                   (p:(complex)list)
                   (a:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0) [10];
        !(a:complex).
            (poly:(complex)list->complex->complex) (p:(complex)list)
            (a:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)
            ==> (?(i:num->complex).
                     !(x:complex).
                         (poly:(complex)list->complex->complex)
                         (p:(complex)list)
                         (x:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0)
                         ==> (?(m:num).
                                  (m:num) <= (SUC:num->num) (n:num) /\
                                  (x:complex) =
                                  (i:num->complex) (m:num))) [11]
        proof
          let a be complex;
          (p:(complex)list) = []
          ==> (?(i:num->complex).
                   !(x:complex).
                       (poly:(complex)list->complex->complex)
                       (p:(complex)list)
                       (x:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)
                       ==> (?(m:num).
                                (m:num) <= (SUC:num->num) (n:num) /\
                                (x:complex) = (i:num->complex) (m:num))) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),5,8,7;
          !(q:(complex)list).
              (LENGTH:(complex)list->num)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              (q:(complex)list)) =
              (SUC:num->num) (n:num)
              ==> ~((poly:(complex)list->complex->complex)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    (q:(complex)list)) =
                    (poly:(complex)list->complex->complex) [])
              ==> (?(i:num->complex).
                       !(x:complex).
                           (poly:(complex)list->complex->complex)
                           ((poly_mul:(complex)list->(complex)list->(complex)list)
                            [(complex_neg:complex->complex) (a:complex);
                             (Cx:real->complex)
                             ((real_of_num:num->real)1)]
                           (q:(complex)list))
                           (x:complex) =
                           (Cx:real->complex)
                           ((real_of_num:num->real)0)
                           ==> (?(m:num).
                                    (m:num) <= (SUC:num->num) (n:num) /\
                                    (x:complex) =
                                    (i:num->complex) (m:num))) [13]
          proof
            let q be (complex)list;
            assume (LENGTH:(complex)list->num)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   (q:(complex)list)) =
                   (SUC:num->num) (n:num) [14];
            assume ~((poly:(complex)list->complex->complex)
                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                     (q:(complex)list)) =
                     (poly:(complex)list->complex->complex) []) [15];
            (LENGTH:(complex)list->num) (q:(complex)list) = (n:num)
            ==> ~((poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  (q:(complex)list)) =
                  (poly:(complex)list->complex->complex) [])
            ==> (!(p:(complex)list).
                     ~((poly:(complex)list->complex->complex)
                       (p:(complex)list) =
                       (poly:(complex)list->complex->complex) []) /\
                     (LENGTH:(complex)list->num) (p:(complex)list) =
                     (n:num)
                     ==> (?(i:num->complex).
                              !(x:complex).
                                  (poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                  (x:complex) =
                                  (Cx:real->complex)
                                  ((real_of_num:num->real)0)
                                  ==> (?(m:num).
                                           (m:num) <= (n:num) /\
                                           (x:complex) =
                                           (i:num->complex) (m:num))))
            ==> (?(i:num->complex).
                     !(x:complex).
                         (poly:(complex)list->complex->complex)
                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                          [(complex_neg:complex->complex) (a:complex);
                           (Cx:real->complex)
                           ((real_of_num:num->real)1)]
                         (q:(complex)list))
                         (x:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0)
                         ==> (?(m:num).
                                  (m:num) <= (SUC:num->num) (n:num) /\
                                  (x:complex) =
                                  (i:num->complex) (m:num))) [16]
            proof
              assume (LENGTH:(complex)list->num) (q:(complex)list) =
                     (n:num) [17];
              (poly:(complex)list->complex->complex) (q:(complex)list) =
              (poly:(complex)list->complex->complex) []
              ==> ~((poly:(complex)list->complex->complex)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    (q:(complex)list)) =
                    (poly:(complex)list->complex->complex) [])
              ==> (!(p:(complex)list).
                       ~((poly:(complex)list->complex->complex)
                         (p:(complex)list) =
                         (poly:(complex)list->complex->complex) []) /\
                       (LENGTH:(complex)list->num) (p:(complex)list) =
                       (n:num)
                       ==> (?(i:num->complex).
                                !(x:complex).
                                    (poly:(complex)list->complex->complex)
                                    (p:(complex)list)
                                    (x:complex) =
                                    (Cx:real->complex)
                                    ((real_of_num:num->real)0)
                                    ==> (?(m:num).
                                             (m:num) <= (n:num) /\
                                             (x:complex) =
                                             (i:num->complex) (m:num))))
              ==> (?(i:num->complex).
                       !(x:complex).
                           (poly:(complex)list->complex->complex)
                           ((poly_mul:(complex)list->(complex)list->(complex)list)
                            [(complex_neg:complex->complex) (a:complex);
                             (Cx:real->complex)
                             ((real_of_num:num->real)1)]
                           (q:(complex)list))
                           (x:complex) =
                           (Cx:real->complex)
                           ((real_of_num:num->real)0)
                           ==> (?(m:num).
                                    (m:num) <= (SUC:num->num) (n:num) /\
                                    (x:complex) =
                                    (i:num->complex) (m:num))) [18]
              proof
                assume (poly:(complex)list->complex->complex)
                       (q:(complex)list) =
                       (poly:(complex)list->complex->complex) [] [19];
              qed
                by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [POLY_MUL; poly; COMPLEX_MUL_RZERO; FUN_EQ_THM]),17,19;
              ~((poly:(complex)list->complex->complex)
                (q:(complex)list) =
                (poly:(complex)list->complex->complex) [])
              ==> ~((poly:(complex)list->complex->complex)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    (q:(complex)list)) =
                    (poly:(complex)list->complex->complex) [])
              ==> (!(p:(complex)list).
                       ~((poly:(complex)list->complex->complex)
                         (p:(complex)list) =
                         (poly:(complex)list->complex->complex) []) /\
                       (LENGTH:(complex)list->num) (p:(complex)list) =
                       (n:num)
                       ==> (?(i:num->complex).
                                !(x:complex).
                                    (poly:(complex)list->complex->complex)
                                    (p:(complex)list)
                                    (x:complex) =
                                    (Cx:real->complex)
                                    ((real_of_num:num->real)0)
                                    ==> (?(m:num).
                                             (m:num) <= (n:num) /\
                                             (x:complex) =
                                             (i:num->complex) (m:num))))
              ==> (?(i:num->complex).
                       !(x:complex).
                           (poly:(complex)list->complex->complex)
                           ((poly_mul:(complex)list->(complex)list->(complex)list)
                            [(complex_neg:complex->complex) (a:complex);
                             (Cx:real->complex)
                             ((real_of_num:num->real)1)]
                           (q:(complex)list))
                           (x:complex) =
                           (Cx:real->complex)
                           ((real_of_num:num->real)0)
                           ==> (?(m:num).
                                    (m:num) <= (SUC:num->num) (n:num) /\
                                    (x:complex) =
                                    (i:num->complex) (m:num))) [20]
              proof
                assume ~((poly:(complex)list->complex->complex)
                         (q:(complex)list) =
                         (poly:(complex)list->complex->complex) []) [21];
                !(i:num->complex).
                    (!(x:complex).
                         (poly:(complex)list->complex->complex)
                         (q:(complex)list)
                         (x:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0)
                         ==> (?(m:num).
                                  (m:num) <= (n:num) /\
                                  (x:complex) =
                                  (i:num->complex) (m:num)))
                    ==> (?(i:num->complex).
                             !(x:complex).
                                 (poly:(complex)list->complex->complex)
                                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                                  [(complex_neg:complex->complex)
                                   (a:complex);
                                   (Cx:real->complex)
                                   ((real_of_num:num->real)1)]
                                 (q:(complex)list))
                                 (x:complex) =
                                 (Cx:real->complex)
                                 ((real_of_num:num->real)0)
                                 ==> (?(m:num).
                                          (m:num) <=
                                          (SUC:num->num) (n:num) /\
                                          (x:complex) =
                                          (i:num->complex) (m:num))) [22]
                proof
                  let i be num->complex;
                  assume !(x:complex).
                             (poly:(complex)list->complex->complex)
                             (q:(complex)list)
                             (x:complex) =
                             (Cx:real->complex)
                             ((real_of_num:num->real)0)
                             ==> (?(m:num).
                                      (m:num) <= (n:num) /\
                                      (x:complex) =
                                      (i:num->complex) (m:num)) [23];
                  !(x:complex).
                      (poly:(complex)list->complex->complex)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                      (x:complex) =
                      (Cx:real->complex) ((real_of_num:num->real)0) \/
                      (poly:(complex)list->complex->complex)
                      (q:(complex)list)
                      (x:complex) =
                      (Cx:real->complex) ((real_of_num:num->real)0)
                      ==> (?(m:num).
                               ((m:num) = (SUC:num->num) (n:num) \/
                                (m:num) <= (n:num)) /\
                               (x:complex) =
                               (if (m:num) = (SUC:num->num) (n:num)
                                then (a:complex)
                                else (i:num->complex) (m:num))) [24]
                  proof
                    let x be complex;
                    (complex_add:complex->complex->complex)
                    ((complex_neg:complex->complex) (a:complex))
                    ((complex_mul:complex->complex->complex)
                     (x:complex)
                    ((complex_add:complex->complex->complex)
                     ((Cx:real->complex) ((real_of_num:num->real)1))
                    ((complex_mul:complex->complex->complex)
                     (x:complex)
                    ((Cx:real->complex) ((real_of_num:num->real)0))))) =
                    (Cx:real->complex) ((real_of_num:num->real)0)
                    ==> (x:complex) = (a:complex) [25]
                      by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMPLE_COMPLEX_ARITH_TAC),17,21,23;
                    (poly:(complex)list->complex->complex)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                    (x:complex) =
                    (Cx:real->complex) ((real_of_num:num->real)0)
                    ==> ((SUC:num->num) (n:num) =
                         (SUC:num->num) (n:num) \/
                         (SUC:num->num) (n:num) <= (n:num)) /\
                        (x:complex) =
                        (if (SUC:num->num) (n:num) =
                            (SUC:num->num) (n:num)
                         then (a:complex)
                         else (i:num->complex) ((SUC:num->num) (n:num))) [26]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [poly]),17,21,23,25;
                    (poly:(complex)list->complex->complex)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                    (x:complex) =
                    (Cx:real->complex) ((real_of_num:num->real)0)
                    ==> (?(m:num).
                             ((m:num) = (SUC:num->num) (n:num) \/
                              (m:num) <= (n:num)) /\
                             (x:complex) =
                             (if (m:num) = (SUC:num->num) (n:num)
                              then (a:complex)
                              else (i:num->complex) (m:num))) [27]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (EXISTS_TAC (parse_term "SUC n")) (MP_TAC th))),17,21,23,26;
                    !(m:num).
                        (x:complex) = (i:num->complex) (m:num)
                        ==> (m:num) <= (n:num)
                        ==> (?(m:num).
                                 ((m:num) = (SUC:num->num) (n:num) \/
                                  (m:num) <= (n:num)) /\
                                 (x:complex) =
                                 (if (m:num) = (SUC:num->num) (n:num)
                                  then (a:complex)
                                  else (i:num->complex) (m:num))) [28]
                    proof
                      let m be num;
                      assume (x:complex) = (i:num->complex) (m:num) [29];
                      assume (m:num) <= (n:num) [30];
                      (m:num) = (SUC:num->num) (n:num)
                      ==> (i:num->complex) (m:num) = (a:complex) [31]
                      proof
                        assume (m:num) = (SUC:num->num) (n:num) [32];
                        (SUC:num->num) (n:num) <= (n:num)
                        ==> (i:num->complex) ((SUC:num->num) (n:num)) =
                            (a:complex) [33]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),17,21,23,29,32;
                        (m:num) <= (n:num)
                        ==> (i:num->complex) ((SUC:num->num) (n:num)) =
                            (a:complex) [34]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,21,23,29,32,33;
                        (i:num->complex) ((SUC:num->num) (n:num)) =
                        (a:complex) [35]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "m:num <= n")),17,21,23,30,29,32,34;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,21,23,30,29,32,35;
                      ~((m:num) = (SUC:num->num) (n:num))
                      ==> (i:num->complex) (m:num) =
                          (i:num->complex) (m:num) [36]
                      proof
                        assume ~((m:num) = (SUC:num->num) (n:num)) [37];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),17,21,23,30,29,37;
                      (i:num->complex) (m:num) =
                      (if (m:num) = (SUC:num->num) (n:num)
                       then (a:complex)
                       else (i:num->complex) (m:num)) [38]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),17,21,23,30,29,31,36;
                      ((m:num) = (SUC:num->num) (n:num) \/
                       (m:num) <= (n:num)) /\
                      (x:complex) =
                      (if (m:num) = (SUC:num->num) (n:num)
                       then (a:complex)
                       else (i:num->complex) (m:num)) [39]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,21,23,30,29,38;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m:num")),17,21,23,30,29,39;
                    (?(m:num).
                         (m:num) <= (n:num) /\
                         (x:complex) = (i:num->complex) (m:num))
                    ==> (?(m:num).
                             ((m:num) = (SUC:num->num) (n:num) \/
                              (m:num) <= (n:num)) /\
                             (x:complex) =
                             (if (m:num) = (SUC:num->num) (n:num)
                              then (a:complex)
                              else (i:num->complex) (m:num))) [40]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") STRIP_ASSUME_TAC)),17,21,23,28;
                    (poly:(complex)list->complex->complex)
                    (q:(complex)list)
                    (x:complex) =
                    (Cx:real->complex) ((real_of_num:num->real)0)
                    ==> (?(m:num).
                             ((m:num) = (SUC:num->num) (n:num) \/
                              (m:num) <= (n:num)) /\
                             (x:complex) =
                             (if (m:num) = (SUC:num->num) (n:num)
                              then (a:complex)
                              else (i:num->complex) (m:num))) [41]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),17,21,23,40;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),17,21,23,27,41;
                  !(x:complex).
                      (poly:(complex)list->complex->complex)
                      ((poly_mul:(complex)list->(complex)list->(complex)list)
                       [(complex_neg:complex->complex) (a:complex);
                        (Cx:real->complex) ((real_of_num:num->real)1)]
                      (q:(complex)list))
                      (x:complex) =
                      (Cx:real->complex) ((real_of_num:num->real)0)
                      ==> (?(m:num).
                               (m:num) <= (SUC:num->num) (n:num) /\
                               (x:complex) =
                               (\(m:num).
                                    if (m:num) = (SUC:num->num) (n:num)
                                    then (a:complex)
                                    else (i:num->complex) (m:num))
                               (m:num)) [42]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [POLY_MUL; LE; COMPLEX_ENTIRE])),17,21,23,24;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\m. if m = SUC n then a:complex else i m")),17,21,23,42;
                (?(i:num->complex).
                     !(x:complex).
                         (poly:(complex)list->complex->complex)
                         (q:(complex)list)
                         (x:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0)
                         ==> (?(m:num).
                                  (m:num) <= (n:num) /\
                                  (x:complex) =
                                  (i:num->complex) (m:num)))
                ==> (?(i:num->complex).
                         !(x:complex).
                             (poly:(complex)list->complex->complex)
                             ((poly_mul:(complex)list->(complex)list->(complex)list)
                              [(complex_neg:complex->complex)
                               (a:complex);
                               (Cx:real->complex)
                               ((real_of_num:num->real)1)]
                             (q:(complex)list))
                             (x:complex) =
                             (Cx:real->complex)
                             ((real_of_num:num->real)0)
                             ==> (?(m:num).
                                      (m:num) <= (SUC:num->num) (n:num) /\
                                      (x:complex) =
                                      (i:num->complex) (m:num))) [43]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "i:num->complex"))),17,21,22;
                (~((poly:(complex)list->complex->complex)
                   (q:(complex)list) =
                   (poly:(complex)list->complex->complex) []) /\
                 (LENGTH:(complex)list->num) (q:(complex)list) =
                 (n:num)
                 ==> (?(i:num->complex).
                          !(x:complex).
                              (poly:(complex)list->complex->complex)
                              (q:(complex)list)
                              (x:complex) =
                              (Cx:real->complex)
                              ((real_of_num:num->real)0)
                              ==> (?(m:num).
                                       (m:num) <= (n:num) /\
                                       (x:complex) =
                                       (i:num->complex) (m:num))))
                ==> (?(i:num->complex).
                         !(x:complex).
                             (poly:(complex)list->complex->complex)
                             ((poly_mul:(complex)list->(complex)list->(complex)list)
                              [(complex_neg:complex->complex)
                               (a:complex);
                               (Cx:real->complex)
                               ((real_of_num:num->real)1)]
                             (q:(complex)list))
                             (x:complex) =
                             (Cx:real->complex)
                             ((real_of_num:num->real)0)
                             ==> (?(m:num).
                                      (m:num) <= (SUC:num->num) (n:num) /\
                                      (x:complex) =
                                      (i:num->complex) (m:num))) [44]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),17,21,43;
                (!(p:(complex)list).
                     ~((poly:(complex)list->complex->complex)
                       (p:(complex)list) =
                       (poly:(complex)list->complex->complex) []) /\
                     (LENGTH:(complex)list->num) (p:(complex)list) =
                     (n:num)
                     ==> (?(i:num->complex).
                              !(x:complex).
                                  (poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                  (x:complex) =
                                  (Cx:real->complex)
                                  ((real_of_num:num->real)0)
                                  ==> (?(m:num).
                                           (m:num) <= (n:num) /\
                                           (x:complex) =
                                           (i:num->complex) (m:num))))
                ==> (?(i:num->complex).
                         !(x:complex).
                             (poly:(complex)list->complex->complex)
                             ((poly_mul:(complex)list->(complex)list->(complex)list)
                              [(complex_neg:complex->complex)
                               (a:complex);
                               (Cx:real->complex)
                               ((real_of_num:num->real)1)]
                             (q:(complex)list))
                             (x:complex) =
                             (Cx:real->complex)
                             ((real_of_num:num->real)0)
                             ==> (?(m:num).
                                      (m:num) <= (SUC:num->num) (n:num) /\
                                      (x:complex) =
                                      (i:num->complex) (m:num))) [45]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "q:complex list")))),17,21,44;
              qed
                by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (K ALL_TAC)),17,21,45;
            qed
              by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "poly q = poly []")),17,18,20;
            (LENGTH:(complex)list->num)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            (q:(complex)list)) =
            (SUC:num->num) (n:num)
            ==> ~((poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  (q:(complex)list)) =
                  (poly:(complex)list->complex->complex) [])
            ==> (!(p:(complex)list).
                     ~((poly:(complex)list->complex->complex)
                       (p:(complex)list) =
                       (poly:(complex)list->complex->complex) []) /\
                     (LENGTH:(complex)list->num) (p:(complex)list) =
                     (n:num)
                     ==> (?(i:num->complex).
                              !(x:complex).
                                  (poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                  (x:complex) =
                                  (Cx:real->complex)
                                  ((real_of_num:num->real)0)
                                  ==> (?(m:num).
                                           (m:num) <= (n:num) /\
                                           (x:complex) =
                                           (i:num->complex) (m:num))))
            ==> (?(i:num->complex).
                     !(x:complex).
                         (poly:(complex)list->complex->complex)
                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                          [(complex_neg:complex->complex) (a:complex);
                           (Cx:real->complex)
                           ((real_of_num:num->real)1)]
                         (q:(complex)list))
                         (x:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0)
                         ==> (?(m:num).
                                  (m:num) <= (SUC:num->num) (n:num) /\
                                  (x:complex) =
                                  (i:num->complex) (m:num))) [46]
              by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [POLY_LENGTH_MUL; SUC_INJ]),16;
            ~((poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              (q:(complex)list)) =
              (poly:(complex)list->complex->complex) [])
            ==> (!(p:(complex)list).
                     ~((poly:(complex)list->complex->complex)
                       (p:(complex)list) =
                       (poly:(complex)list->complex->complex) []) /\
                     (LENGTH:(complex)list->num) (p:(complex)list) =
                     (n:num)
                     ==> (?(i:num->complex).
                              !(x:complex).
                                  (poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                  (x:complex) =
                                  (Cx:real->complex)
                                  ((real_of_num:num->real)0)
                                  ==> (?(m:num).
                                           (m:num) <= (n:num) /\
                                           (x:complex) =
                                           (i:num->complex) (m:num))))
            ==> (?(i:num->complex).
                     !(x:complex).
                         (poly:(complex)list->complex->complex)
                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                          [(complex_neg:complex->complex) (a:complex);
                           (Cx:real->complex)
                           ((real_of_num:num->real)1)]
                         (q:(complex)list))
                         (x:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0)
                         ==> (?(m:num).
                                  (m:num) <= (SUC:num->num) (n:num) /\
                                  (x:complex) =
                                  (i:num->complex) (m:num))) [47]
              by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),14,46;
            (!(p:(complex)list).
                 ~((poly:(complex)list->complex->complex)
                   (p:(complex)list) =
                   (poly:(complex)list->complex->complex) []) /\
                 (LENGTH:(complex)list->num) (p:(complex)list) =
                 (n:num)
                 ==> (?(i:num->complex).
                          !(x:complex).
                              (poly:(complex)list->complex->complex)
                              (p:(complex)list)
                              (x:complex) =
                              (Cx:real->complex)
                              ((real_of_num:num->real)0)
                              ==> (?(m:num).
                                       (m:num) <= (n:num) /\
                                       (x:complex) =
                                       (i:num->complex) (m:num))))
            ==> (?(i:num->complex).
                     !(x:complex).
                         (poly:(complex)list->complex->complex)
                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                          [(complex_neg:complex->complex) (a:complex);
                           (Cx:real->complex)
                           ((real_of_num:num->real)1)]
                         (q:(complex)list))
                         (x:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0)
                         ==> (?(m:num).
                                  (m:num) <= (SUC:num->num) (n:num) /\
                                  (x:complex) =
                                  (i:num->complex) (m:num))) [48]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC
  (parse_term
     "~((poly:(complex)list->complex->complex)\n  ((poly_mul:(complex)list->(complex)list->(complex)list)\n   [(complex_neg:complex->complex) (a:complex);\n    (Cx:real->complex) ((real_of_num:num->real)1)]\n  (q:(complex)list)) =\n  (poly:(complex)list->complex->complex) [])")),15,14,47;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_forall)) concl)),5,15,14,48;
          (?(q:(complex)list).
               (p:(complex)list) =
               (poly_mul:(complex)list->(complex)list->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
               (q:(complex)list))
          ==> (?(i:num->complex).
                   !(x:complex).
                       (poly:(complex)list->complex->complex)
                       (p:(complex)list)
                       (x:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)
                       ==> (?(m:num).
                                (m:num) <= (SUC:num->num) (n:num) /\
                                (x:complex) = (i:num->complex) (m:num))) [49]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:complex list") SUBST_ALL_TAC)),5,8,7,13;
          (p:(complex)list) = [] \/
          (?(q:(complex)list).
               (p:(complex)list) =
               (poly_mul:(complex)list->(complex)list->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
               (q:(complex)list))
          ==> (?(i:num->complex).
                   !(x:complex).
                       (poly:(complex)list->complex->complex)
                       (p:(complex)list)
                       (x:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)
                       ==> (?(m:num).
                                (m:num) <= (SUC:num->num) (n:num) /\
                                (x:complex) = (i:num->complex) (m:num))) [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),5,8,7,12,49;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [POLY_LINEAR_DIVIDES]),5,8,7,50;
        (?(a:complex).
             (poly:(complex)list->complex->complex) (p:(complex)list)
             (a:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0))
        ==> (?(i:num->complex).
                 !(x:complex).
                     (poly:(complex)list->complex->complex)
                     (p:(complex)list)
                     (x:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)
                     ==> (?(m:num).
                              (m:num) <= (SUC:num->num) (n:num) /\
                              (x:complex) = (i:num->complex) (m:num))) [51]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN MP_TAC)),5,8,7,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "?a. poly p a = Cx(&0)")),5,8,7,10,51;
      ~(?(a:complex).
            (poly:(complex)list->complex->complex) (p:(complex)list)
            (a:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (?(i:num->complex).
               !(x:complex).
                   (poly:(complex)list->complex->complex)
                   (p:(complex)list)
                   (x:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)
                   ==> (?(m:num).
                            (m:num) <= (SUC:num->num) (n:num) /\
                            (x:complex) = (i:num->complex) (m:num))) [52]
      proof
        assume ~(?(a:complex).
                     (poly:(complex)list->complex->complex)
                     (p:(complex)list)
                     (a:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)) [53];
        (!(a:complex).
             ~((poly:(complex)list->complex->complex) (p:(complex)list)
               (a:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)))
        ==> (?(i:num->complex).
                 !(x:complex).
                     (poly:(complex)list->complex->complex)
                     (p:(complex)list)
                     (x:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)
                     ==> (?(m:num).
                              (m:num) <= (SUC:num->num) (n:num) /\
                              (x:complex) = (i:num->complex) (m:num))) [54]
        proof
          assume !(a:complex).
                     ~((poly:(complex)list->complex->complex)
                       (p:(complex)list)
                       (a:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)) [55];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),5,8,7,55;
        ~(?(a:complex).
              (poly:(complex)list->complex->complex) (p:(complex)list)
              (a:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
        ==> (?(i:num->complex).
                 !(x:complex).
                     (poly:(complex)list->complex->complex)
                     (p:(complex)list)
                     (x:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)
                     ==> (?(m:num).
                              (m:num) <= (SUC:num->num) (n:num) /\
                              (x:complex) = (i:num->complex) (m:num))) [56]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),5,8,7,54;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(?a. poly p a = Cx(&0))")),5,8,7,53,56;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "?a. poly p a = Cx(&0)")),5,8,7,9,52;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let POLY_ROOTS_INDEX_LENGTH = Miz3_inline.prove
 (`!p. ~(poly p = poly [])
       ==> ?i. !x. (poly p(x) = Cx(&0)) ==> ?n. n <= LENGTH p /\ (x = i n)`,
  ("@binding:Complex/cpoly.ml:244:4:POLY_ROOTS_INDEX_LENGTH:0", {miz|!(p:(complex)list). (~(poly p = poly [])
==> (exists i.
         forall x.
             poly p x = Cx (&0)
             ==> (exists n. n <= LENGTH p /\ x = i n))) by MESON_TAC [POLY_ROOTS_INDEX_LEMMA];
|miz}));;

let POLY_ROOTS_FINITE_LEMMA = Miz3_inline.prove
 (`!p. ~(poly p = poly [])
       ==> ?N i. !x. (poly p(x) = Cx(&0)) ==> ?n:num. n < N /\ (x = i n)`,
  ("@binding:Complex/cpoly.ml:249:4:POLY_ROOTS_FINITE_LEMMA:0", {miz|!(p:(complex)list). (((((==>) :bool->bool->bool)
  (((~) :bool->bool)
   ((((=) :(complex->complex)->(complex->complex)->bool)
     ((poly :(complex)list->complex->complex) (p :(complex)list)))
    ((poly :(complex)list->complex->complex) (NIL :(complex)list)))))
 (((?) :(num->bool)->bool)
  (\(N :num).
   (((?) :((num->complex)->bool)->bool)
    (\(i :num->complex).
     (((!) :(complex->bool)->bool)
      (\(x :complex).
       ((((==>) :bool->bool->bool)
         ((((=) :complex->complex->bool)
           (((poly :(complex)list->complex->complex)
             (p :(complex)list)) (x :complex)))
          ((Cx :real->complex)
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))
        (((?) :(num->bool)->bool)
         (\(n :num).
          ((((/\) :bool->bool->bool)
            ((((<) :num->num->bool) (n :num)) (N :num)))
           ((((=) :complex->complex->bool) (x :complex))
            ((i :num->complex) (n :num))))))))))))))) by MESON_TAC [POLY_ROOTS_INDEX_LENGTH; LT_SUC_LE];
|miz}));;

let FINITE_LEMMA = Miz3_inline.prove
 (`!i N P. (!x. P x ==> ?n:num. n < N /\ (x = i n))
           ==> ?a. !x. P x ==> norm(x) < a`,
  ("@binding:Complex/cpoly.ml:254:4:FINITE_LEMMA:0", {miz|!(i:num->complex) (N:num) (P:complex->bool).
    (!(x:complex).
         (P:complex->bool) (x:complex)
         ==> (?(n:num).
                  (n:num) < (N:num) /\
                  (x:complex) = (i:num->complex) (n:num)))
    ==> (?(a:real).
             !(x:complex).
                 (P:complex->bool) (x:complex)
                 ==> (real_lt:real->real->bool)
                     ((complex_norm:complex->real) (x:complex))
                     (a:real)) [1]
proof
  let i be num->complex;
  !(P:complex->bool).
      ?(a:real).
          (!(x:complex). ~(P:complex->bool) (x:complex))
          ==> (!(x:complex).
                   (P:complex->bool) (x:complex)
                   ==> (real_lt:real->real->bool)
                       ((complex_norm:complex->real) (x:complex))
                       (a:real)) [2] by MESON_TAC [];
  !(P:complex->bool).
      ?(a:real).
          (!(x:complex).
               (P:complex->bool) (x:complex)
               ==> (?(n:num).
                        (n:num) < 0 /\
                        (x:complex) = (i:num->complex) (n:num)))
          ==> (!(x:complex).
                   (P:complex->bool) (x:complex)
                   ==> (real_lt:real->real->bool)
                       ((complex_norm:complex->real) (x:complex))
                       (a:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LT]),2;
  !(N:num).
      (!(P:complex->bool).
           ?(a:real).
               (!(x:complex).
                    (P:complex->bool) (x:complex)
                    ==> (?(n:num).
                             (n:num) < (N:num) /\
                             (x:complex) = (i:num->complex) (n:num)))
               ==> (!(x:complex).
                        (P:complex->bool) (x:complex)
                        ==> (real_lt:real->real->bool)
                            ((complex_norm:complex->real) (x:complex))
                            (a:real)))
      ==> (!(P:complex->bool).
               ?(a:real).
                   (!(x:complex).
                        (P:complex->bool) (x:complex)
                        ==> (?(n:num).
                                 (n:num) < (SUC:num->num) (N:num) /\
                                 (x:complex) = (i:num->complex) (n:num)))
                   ==> (!(x:complex).
                            (P:complex->bool) (x:complex)
                            ==> (real_lt:real->real->bool)
                                ((complex_norm:complex->real)
                                (x:complex))
                                (a:real))) [4]
  proof
    let N be num;
    assume !(P:complex->bool).
               ?(a:real).
                   (!(x:complex).
                        (P:complex->bool) (x:complex)
                        ==> (?(n:num).
                                 (n:num) < (N:num) /\
                                 (x:complex) = (i:num->complex) (n:num)))
                   ==> (!(x:complex).
                            (P:complex->bool) (x:complex)
                            ==> (real_lt:real->real->bool)
                                ((complex_norm:complex->real)
                                (x:complex))
                                (a:real)) [5];
    !(P:complex->bool).
        ?(a:real).
            (!(x:complex).
                 (P:complex->bool) (x:complex)
                 ==> (?(n:num).
                          (n:num) < (SUC:num->num) (N:num) /\
                          (x:complex) = (i:num->complex) (n:num)))
            ==> (!(x:complex).
                     (P:complex->bool) (x:complex)
                     ==> (real_lt:real->real->bool)
                         ((complex_norm:complex->real) (x:complex))
                         (a:real)) [6]
    proof
      let P be complex->bool;
      !(a:real).
          ((!(x:complex).
                (\(z:complex).
                     (P:complex->bool) (z:complex) /\
                     ~((z:complex) = (i:num->complex) (N:num)))
                (x:complex)
                ==> (?(n:num).
                         (n:num) < (N:num) /\
                         (x:complex) = (i:num->complex) (n:num)))
           ==> (!(x:complex).
                    (\(z:complex).
                         (P:complex->bool) (z:complex) /\
                         ~((z:complex) = (i:num->complex) (N:num)))
                    (x:complex)
                    ==> (real_lt:real->real->bool)
                        ((complex_norm:complex->real) (x:complex))
                        (a:real)))
          ==> (?(a:real).
                   (!(x:complex).
                        (P:complex->bool) (x:complex)
                        ==> (?(n:num).
                                 (n:num) < (SUC:num->num) (N:num) /\
                                 (x:complex) = (i:num->complex) (n:num)))
                   ==> (!(x:complex).
                            (P:complex->bool) (x:complex)
                            ==> (real_lt:real->real->bool)
                                ((complex_norm:complex->real)
                                (x:complex))
                                (a:real))) [7]
      proof
        let a be real;
        assume (!(x:complex).
                    (\(z:complex).
                         (P:complex->bool) (z:complex) /\
                         ~((z:complex) = (i:num->complex) (N:num)))
                    (x:complex)
                    ==> (?(n:num).
                             (n:num) < (N:num) /\
                             (x:complex) = (i:num->complex) (n:num)))
               ==> (!(x:complex).
                        (\(z:complex).
                             (P:complex->bool) (z:complex) /\
                             ~((z:complex) = (i:num->complex) (N:num)))
                        (x:complex)
                        ==> (real_lt:real->real->bool)
                            ((complex_norm:complex->real) (x:complex))
                            (a:real)) [8];
        !(x:complex).
            (real_lt:real->real->bool)
            ((complex_norm:complex->real) (x:complex))
            ((real_add:real->real->real)
             ((real_abs:real->real) (a:real))
            ((real_add:real->real->real)
             ((complex_norm:complex->real) (x:complex))
            ((real_of_num:num->real)1))) [9] from REAL_ARITH_TAC;
        !(x:complex) (y:complex).
            (real_lt:real->real->bool)
            ((complex_norm:complex->real) (x:complex))
            (a:real)
            ==> (real_lt:real->real->bool)
                ((complex_norm:complex->real) (x:complex))
                ((real_add:real->real->real)
                 ((real_abs:real->real) (a:real))
                ((real_add:real->real->real)
                 ((complex_norm:complex->real) (y:complex))
                ((real_of_num:num->real)1))) [10]
        proof
          let x y be complex;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((complex_norm:complex->real) (y:complex))
          ==> (real_lt:real->real->bool)
              ((complex_norm:complex->real) (x:complex))
              (a:real)
          ==> (real_lt:real->real->bool)
              ((complex_norm:complex->real) (x:complex))
              ((real_add:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_add:real->real->real)
               ((complex_norm:complex->real) (y:complex))
              ((real_of_num:num->real)1))) [11] from REAL_ARITH_TAC;
        qed
          by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "y:complex") COMPLEX_NORM_POS)),11;
        (!(x:complex).
             (real_lt:real->real->bool)
             ((complex_norm:complex->real) (x:complex))
             ((real_add:real->real->real)
              ((real_abs:real->real) (a:real))
             ((real_add:real->real->real)
              ((complex_norm:complex->real) (x:complex))
             ((real_of_num:num->real)1)))) /\
        (!(x:complex) (y:complex).
             (real_lt:real->real->bool)
             ((complex_norm:complex->real) (x:complex))
             (a:real)
             ==> (real_lt:real->real->bool)
                 ((complex_norm:complex->real) (x:complex))
                 ((real_add:real->real->real)
                  ((real_abs:real->real) (a:real))
                 ((real_add:real->real->real)
                  ((complex_norm:complex->real) (y:complex))
                 ((real_of_num:num->real)1)))) [12]
          by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),9,10;
        ((!(x:complex).
              (P:complex->bool) (x:complex) /\
              ~((x:complex) = (i:num->complex) (N:num))
              ==> (?(n:num).
                       (n:num) < (N:num) /\
                       (x:complex) = (i:num->complex) (n:num)))
         ==> (!(x:complex).
                  (P:complex->bool) (x:complex) /\
                  ~((x:complex) = (i:num->complex) (N:num))
                  ==> (real_lt:real->real->bool)
                      ((complex_norm:complex->real) (x:complex))
                      (a:real)))
        ==> (!(x:complex).
                 (P:complex->bool) (x:complex)
                 ==> (?(n:num).
                          ((n:num) = (N:num) \/ (n:num) < (N:num)) /\
                          (x:complex) = (i:num->complex) (n:num)))
        ==> (!(x:complex).
                 (P:complex->bool) (x:complex)
                 ==> (real_lt:real->real->bool)
                     ((complex_norm:complex->real) (x:complex))
                     ((real_add:real->real->real)
                      ((real_abs:real->real) (a:real))
                     ((real_add:real->real->real)
                      ((complex_norm:complex->real)
                      ((i:num->complex) (N:num)))
                     ((real_of_num:num->real)1)))) [13] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "(!(x:complex).\n     (real_lt:real->real->bool) ((complex_norm:complex->real) (x:complex))\n     ((real_add:real->real->real) ((real_abs:real->real) (a:real))\n     ((real_add:real->real->real) ((complex_norm:complex->real) (x:complex))\n     ((real_of_num:num->real)1)))) /\\\n(!(x:complex) (y:complex).\n     (real_lt:real->real->bool) ((complex_norm:complex->real) (x:complex))\n     (a:real)\n     ==> (real_lt:real->real->bool)\n         ((complex_norm:complex->real) (x:complex))\n         ((real_add:real->real->real) ((real_abs:real->real) (a:real))\n         ((real_add:real->real->real)\n          ((complex_norm:complex->real) (y:complex))\n         ((real_of_num:num->real)1))))")
  (fun th -> then_ (MP_TAC th) (MESON_TAC []))),12;
        ((!(x:complex).
              (\(z:complex).
                   (P:complex->bool) (z:complex) /\
                   ~((z:complex) = (i:num->complex) (N:num)))
              (x:complex)
              ==> (?(n:num).
                       (n:num) < (N:num) /\
                       (x:complex) = (i:num->complex) (n:num)))
         ==> (!(x:complex).
                  (\(z:complex).
                       (P:complex->bool) (z:complex) /\
                       ~((z:complex) = (i:num->complex) (N:num)))
                  (x:complex)
                  ==> (real_lt:real->real->bool)
                      ((complex_norm:complex->real) (x:complex))
                      (a:real)))
        ==> (!(x:complex).
                 (P:complex->bool) (x:complex)
                 ==> (?(n:num).
                          (n:num) < (SUC:num->num) (N:num) /\
                          (x:complex) = (i:num->complex) (n:num)))
        ==> (!(x:complex).
                 (P:complex->bool) (x:complex)
                 ==> (real_lt:real->real->bool)
                     ((complex_norm:complex->real) (x:complex))
                     ((real_add:real->real->real)
                      ((real_abs:real->real) (a:real))
                     ((real_add:real->real->real)
                      ((complex_norm:complex->real)
                      ((i:num->complex) (N:num)))
                     ((real_of_num:num->real)1)))) [14]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LT])),13;
        (!(x:complex).
             (P:complex->bool) (x:complex)
             ==> (?(n:num).
                      (n:num) < (SUC:num->num) (N:num) /\
                      (x:complex) = (i:num->complex) (n:num)))
        ==> (!(x:complex).
                 (P:complex->bool) (x:complex)
                 ==> (real_lt:real->real->bool)
                     ((complex_norm:complex->real) (x:complex))
                     ((real_add:real->real->real)
                      ((real_abs:real->real) (a:real))
                     ((real_add:real->real->real)
                      ((complex_norm:complex->real)
                      ((i:num->complex) (N:num)))
                     ((real_of_num:num->real)1)))) [15]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC)),8,14;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "(real_add:real->real->real) ((real_abs:real->real) (a:real))\n((real_add:real->real->real)\n ((complex_norm:complex->real) ((i:num->complex) (N:num)))\n((real_of_num:num->real)1))"))),8,15;
      (?(a:real).
           (!(x:complex).
                (\(z:complex).
                     (P:complex->bool) (z:complex) /\
                     ~((z:complex) = (i:num->complex) (N:num)))
                (x:complex)
                ==> (?(n:num).
                         (n:num) < (N:num) /\
                         (x:complex) = (i:num->complex) (n:num)))
           ==> (!(x:complex).
                    (\(z:complex).
                         (P:complex->bool) (z:complex) /\
                         ~((z:complex) = (i:num->complex) (N:num)))
                    (x:complex)
                    ==> (real_lt:real->real->bool)
                        ((complex_norm:complex->real) (x:complex))
                        (a:real)))
      ==> (?(a:real).
               (!(x:complex).
                    (P:complex->bool) (x:complex)
                    ==> (?(n:num).
                             (n:num) < (SUC:num->num) (N:num) /\
                             (x:complex) = (i:num->complex) (n:num)))
               ==> (!(x:complex).
                        (P:complex->bool) (x:complex)
                        ==> (real_lt:real->real->bool)
                            ((complex_norm:complex->real) (x:complex))
                            (a:real))) [16]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "a:real")))),7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  ((o) MP_TAC (SPEC (parse_term "\\z. P z /\\ ~(z = (i:num->complex) N)")))),5,16;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),5,6;
  !(N:num) (P:complex->bool).
      ?(a:real).
          (!(x:complex).
               (P:complex->bool) (x:complex)
               ==> (?(n:num).
                        (n:num) < (N:num) /\
                        (x:complex) = (i:num->complex) (n:num)))
          ==> (!(x:complex).
                   (P:complex->bool) (x:complex)
                   ==> (real_lt:real->real->bool)
                       ((complex_norm:complex->real) (x:complex))
                       (a:real)) [17]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [RIGHT_IMP_EXISTS_THM]),17;
|miz}));;

let POLY_ROOTS_FINITE = Miz3_inline.prove
 (`!p. ~(poly p = poly []) <=>
       ?N i. !x. (poly p(x) = Cx(&0)) ==> ?n:num. n < N /\ (x = i n)`,
  ("@binding:Complex/cpoly.ml:271:4:POLY_ROOTS_FINITE:0", {miz|!(p:(complex)list). (((((=) :bool->bool->bool)
  (((~) :bool->bool)
   ((((=) :(complex->complex)->(complex->complex)->bool)
     ((poly :(complex)list->complex->complex) (p :(complex)list)))
    ((poly :(complex)list->complex->complex) (NIL :(complex)list)))))
 (((?) :(num->bool)->bool)
  (\(N :num).
   (((?) :((num->complex)->bool)->bool)
    (\(i :num->complex).
     (((!) :(complex->bool)->bool)
      (\(x :complex).
       ((((==>) :bool->bool->bool)
         ((((=) :complex->complex->bool)
           (((poly :(complex)list->complex->complex)
             (p :(complex)list)) (x :complex)))
          ((Cx :real->complex)
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))
        (((?) :(num->bool)->bool)
         (\(n :num).
          ((((/\) :bool->bool->bool)
            ((((<) :num->num->bool) (n :num)) (N :num)))
           ((((=) :complex->complex->bool) (x :complex))
            ((i :num->complex) (n :num)))))))))))))))
proof
  let p be (complex)list;
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :(complex->complex)->(complex->complex)->bool)
       ((poly :(complex)list->complex->complex) (p :(complex)list)))
      ((poly :(complex)list->complex->complex) (NIL :(complex)list)))))
   (((?) :(num->bool)->bool)
    (\(N :num).
     (((?) :((num->complex)->bool)->bool)
      (\(i :num->complex).
       (((!) :(complex->bool)->bool)
        (\(x :complex).
         ((((==>) :bool->bool->bool)
           ((((=) :complex->complex->bool)
             (((poly :(complex)list->complex->complex)
               (p :(complex)list)) (x :complex)))
            ((Cx :real->complex)
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))
          (((?) :(num->bool)->bool)
           (\(n :num).
            ((((/\) :bool->bool->bool)
              ((((<) :num->num->bool) (n :num)) (N :num)))
             ((((=) :complex->complex->bool) (x :complex))
              ((i :num->complex) (n :num)))))))))))))) [forward] by REWRITE_TAC [POLY_ROOTS_FINITE_LEMMA];
  ((((==>) :bool->bool->bool)
    (((?) :(num->bool)->bool)
     (\(N :num).
      (((?) :((num->complex)->bool)->bool)
       (\(i :num->complex).
        (((!) :(complex->bool)->bool)
         (\(x :complex).
          ((((==>) :bool->bool->bool)
            ((((=) :complex->complex->bool)
              (((poly :(complex)list->complex->complex)
                (p :(complex)list)) (x :complex)))
             ((Cx :real->complex)
              ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((/\) :bool->bool->bool)
               ((((<) :num->num->bool) (n :num)) (N :num)))
              ((((=) :complex->complex->bool) (x :complex))
               ((i :num->complex) (n :num))))))))))))))
   (((~) :bool->bool)
    ((((=) :(complex->complex)->(complex->complex)->bool)
      ((poly :(complex)list->complex->complex) (p :(complex)list)))
     ((poly :(complex)list->complex->complex) (NIL :(complex)list))))) [backward]
  proof
    (((!) :(num->bool)->bool)
     (\(N :num).
      (((!) :((num->complex)->bool)->bool)
       (\(i :num->complex).
        ((((==>) :bool->bool->bool)
          (((!) :(complex->bool)->bool)
           (\(x :complex).
            ((((==>) :bool->bool->bool)
              ((((=) :complex->complex->bool)
                (((poly :(complex)list->complex->complex)
                  (p :(complex)list)) (x :complex)))
               ((Cx :real->complex)
                ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))
             (((?) :(num->bool)->bool)
              (\(n :num).
               ((((/\) :bool->bool->bool)
                 ((((<) :num->num->bool) (n :num)) (N :num)))
                ((((=) :complex->complex->bool) (x :complex))
                 ((i :num->complex) (n :num))))))))))
         (((?) :(complex->bool)->bool)
          (\(x :complex).
           (((~) :bool->bool)
            ((((=) :complex->complex->bool)
              (((poly :(complex)list->complex->complex) (p :(complex)list))
               (x :complex)))
             ((Cx :real->complex)
              ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))))))))) [sufficient]
    proof
      ((((==>) :bool->bool->bool)
        (((!) :((num->complex)->bool)->bool)
         (\(i :num->complex).
          (((!) :(num->bool)->bool)
           (\(N :num).
            ((((==>) :bool->bool->bool)
              (((!) :(complex->bool)->bool)
               (\(x :complex).
                ((((==>) :bool->bool->bool)
                  ((\(x :complex).
                    ((((=) :complex->complex->bool)
                      (((poly :(complex)list->complex->complex)
                        (p :(complex)list)) (x :complex)))
                     ((Cx :real->complex)
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num) (_0 :num)))))) (x :complex)))
                 (((?) :(num->bool)->bool)
                  (\(n :num).
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool) (n :num)) (N :num)))
                    ((((=) :complex->complex->bool) (x :complex))
                     ((i :num->complex) (n :num))))))))))
             (((?) :(real->bool)->bool)
              (\(a :real).
               (((!) :(complex->bool)->bool)
                (\(x :complex).
                 ((((==>) :bool->bool->bool)
                   ((\(x :complex).
                     ((((=) :complex->complex->bool)
                       (((poly :(complex)list->complex->complex)
                         (p :(complex)list)) (x :complex)))
                      ((Cx :real->complex)
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) (_0 :num)))))) (x :complex)))
                  (((real_lt :real->real->bool)
                    ((complex_norm :complex->real) (x :complex))) (a :real)))))))))))))
       (((!) :(num->bool)->bool)
        (\(N :num).
         (((!) :((num->complex)->bool)->bool)
          (\(i :num->complex).
           ((((==>) :bool->bool->bool)
             (((!) :(complex->bool)->bool)
              (\(x :complex).
               ((((==>) :bool->bool->bool)
                 ((((=) :complex->complex->bool)
                   (((poly :(complex)list->complex->complex)
                     (p :(complex)list)) (x :complex)))
                  ((Cx :real->complex)
                   ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))
                (((?) :(num->bool)->bool)
                 (\(n :num).
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool) (n :num)) (N :num)))
                   ((((=) :complex->complex->bool) (x :complex))
                    ((i :num->complex) (n :num))))))))))
            (((?) :(complex->bool)->bool)
             (\(x :complex).
              (((~) :bool->bool)
               ((((=) :complex->complex->bool)
                 (((poly :(complex)list->complex->complex)
                   (p :(complex)list)) (x :complex)))
                ((Cx :real->complex)
                 ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))))))))) [sufficient2] by (REWRITE_TAC [] THEN MESON_TAC [REAL_ARITH (parse_term "~(abs(x) < x)"); COMPLEX_NORM_CX]);
    qed by MP_TAC
      (GENL [parse_term "i:num->complex"; parse_term "N:num"]
         (SPECL
            [parse_term "i:num->complex";
            parse_term "N:num";
            parse_term "\\x. poly p x = Cx(&0)"] FINITE_LEMMA)), sufficient2;
  qed by REWRITE_TAC [FUN_EQ_THM; LEFT_IMP_EXISTS_THM; NOT_FORALL_THM; poly], sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence get entirety and cancellation for polynomials.                      *)
(* ------------------------------------------------------------------------- *)

let POLY_ENTIRE_LEMMA = Miz3_inline.prove
 (`!p q. ~(poly p = poly []) /\ ~(poly q = poly [])
         ==> ~(poly (p ** q) = poly [])`,
  ("@binding:Complex/cpoly.ml:285:4:POLY_ENTIRE_LEMMA:0", {miz|!(p:(complex)list) (q:(complex)list).
    ~((poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) []) /\
    ~((poly:(complex)list->complex->complex) (q:(complex)list) =
      (poly:(complex)list->complex->complex) [])
    ==> ~((poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
          (q:(complex)list)) =
          (poly:(complex)list->complex->complex) []) [1]
proof
  let p q be (complex)list;
  !(N2:num) (i2:num->complex).
      (!(x:complex).
           (poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)
           ==> (?(n:num).
                    (n:num) < (N2:num) /\
                    (x:complex) = (i2:num->complex) (n:num)))
      ==> (?(N:num) (i:num->complex).
               !(x:complex).
                   (poly:(complex)list->complex->complex)
                   (p:(complex)list)
                   (x:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)
                   ==> (?(n:num).
                            (n:num) < (N:num) /\
                            (x:complex) = (i:num->complex) (n:num)))
      ==> (?(N:num) (i:num->complex).
               !(x:complex).
                   (poly:(complex)list->complex->complex)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (p:(complex)list)
                   (q:(complex)list))
                   (x:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)
                   ==> (?(n:num).
                            (n:num) < (N:num) /\
                            (x:complex) = (i:num->complex) (n:num))) [2]
  proof
    let N2 be num;
    let i2 be num->complex;
    assume !(x:complex).
               (poly:(complex)list->complex->complex) (q:(complex)list)
               (x:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)
               ==> (?(n:num).
                        (n:num) < (N2:num) /\
                        (x:complex) = (i2:num->complex) (n:num)) [3];
    !(N1:num) (i1:num->complex).
        (!(x:complex).
             (poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)
             ==> (?(n:num).
                      (n:num) < (N1:num) /\
                      (x:complex) = (i1:num->complex) (n:num)))
        ==> (?(N:num) (i:num->complex).
                 !(x:complex).
                     (poly:(complex)list->complex->complex)
                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                      (p:(complex)list)
                     (q:(complex)list))
                     (x:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)
                     ==> (?(n:num).
                              (n:num) < (N:num) /\
                              (x:complex) = (i:num->complex) (n:num))) [4]
    proof
      let N1 be num;
      let i1 be num->complex;
      assume !(x:complex).
                 (poly:(complex)list->complex->complex)
                 (p:(complex)list)
                 (x:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)
                 ==> (?(n:num).
                          (n:num) < (N1:num) /\
                          (x:complex) = (i1:num->complex) (n:num)) [5];
      !(x:complex).
          (poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
          (q:(complex)list))
          (x:complex) =
          (Cx:real->complex) ((real_of_num:num->real)0)
          ==> (?(n:num).
                   (n:num) < (N1:num) + (N2:num) /\
                   (x:complex) =
                   (\(n:num).
                        if (n:num) < (N1:num)
                        then (i1:num->complex) (n:num)
                        else (i2:num->complex) ((n:num) - (N1:num)))
                   (n:num)) [6]
      proof
        let x be complex;
        !(n:num).
            (n:num) < (N1:num) /\
            (x:complex) = (i1:num->complex) (n:num)
            ==> (?(n:num).
                     (n:num) < (N1:num) + (N2:num) /\
                     (x:complex) =
                     (if (n:num) < (N1:num)
                      then (i1:num->complex) (n:num)
                      else (i2:num->complex) ((n:num) - (N1:num)))) [7]
        proof
          let n be num;
          assume (n:num) < (N1:num) /\
                 (x:complex) = (i1:num->complex) (n:num) [8];
          (n:num) < (N1:num) ==> (n:num) < (N1:num) + (N2:num) [9]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),3,5,8;
          (n:num) < (N1:num) + (N2:num) [10]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC CONJUNCT1)),3,5,8,9;
          (n:num) < (N1:num) + (N2:num) /\
          (x:complex) =
          (if (n:num) < (N1:num)
           then (i1:num->complex) (n:num)
           else (i2:num->complex) ((n:num) - (N1:num))) [11]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,8,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "n:num")),3,5,8,11;
        !(n:num).
            (n:num) < (N2:num) /\
            (x:complex) = (i2:num->complex) (n:num)
            ==> (?(n:num).
                     (n:num) < (N1:num) + (N2:num) /\
                     (x:complex) =
                     (if (n:num) < (N1:num)
                      then (i1:num->complex) (n:num)
                      else (i2:num->complex) ((n:num) - (N1:num)))) [12]
        proof
          let n be num;
          assume (n:num) < (N2:num) /\
                 (x:complex) = (i2:num->complex) (n:num) [13];
          (n:num) = ((N1:num) + (n:num)) - (N1:num) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),3,5,13;
          (i2:num->complex) (n:num) =
          (i2:num->complex) (((N1:num) + (n:num)) - (N1:num)) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),3,5,13,14;
          (i2:num->complex) (n:num) =
          (if (N1:num) + (n:num) < (N1:num)
           then (i1:num->complex) ((N1:num) + (n:num))
           else (i2:num->complex) (((N1:num) + (n:num)) - (N1:num))) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "~(m + n < m:num)")]),3,5,13,15;
          (N1:num) + (n:num) < (N1:num) + (N2:num) /\
          (x:complex) =
          (if (N1:num) + (n:num) < (N1:num)
           then (i1:num->complex) ((N1:num) + (n:num))
           else (i2:num->complex) (((N1:num) + (n:num)) - (N1:num))) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LT_ADD_LCANCEL]),3,5,13,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "N1 + n:num")),3,5,13,17;
        (poly:(complex)list->complex->complex) (p:(complex)list)
        (x:complex) =
        (Cx:real->complex) ((real_of_num:num->real)0) \/
        (poly:(complex)list->complex->complex) (q:(complex)list)
        (x:complex) =
        (Cx:real->complex) ((real_of_num:num->real)0)
        ==> (?(n:num).
                 (n:num) < (N1:num) + (N2:num) /\
                 (x:complex) =
                 (if (n:num) < (N1:num)
                  then (i1:num->complex) (n:num)
                  else (i2:num->complex) ((n:num) - (N1:num)))) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (DISCH_THEN
  (DISJ_CASES_THEN (ANTE_RES_THEN (X_CHOOSE_TAC (parse_term "n:num"))))),3,5,7,12;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [COMPLEX_ENTIRE; POLY_MUL])),3,5,18;
      ?(i:num->complex).
          !(x:complex).
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (p:(complex)list)
              (q:(complex)list))
              (x:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0)
              ==> (?(n:num).
                       (n:num) < (N1:num) + (N2:num) /\
                       (x:complex) = (i:num->complex) (n:num)) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term "\\n:num. if n < N1 then i1(n):complex else i2(n - N1)")),3,5,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "N1 + N2:num")),3,5,19;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "N1:num")
     (X_CHOOSE_TAC (parse_term "i1:num->complex")))),3,4;
  (?(N:num) (i:num->complex).
       !(x:complex).
           (poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)
           ==> (?(n:num).
                    (n:num) < (N:num) /\
                    (x:complex) = (i:num->complex) (n:num)))
  ==> (?(N:num) (i:num->complex).
           !(x:complex).
               (poly:(complex)list->complex->complex) (p:(complex)list)
               (x:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)
               ==> (?(n:num).
                        (n:num) < (N:num) /\
                        (x:complex) = (i:num->complex) (n:num)))
  ==> (?(N:num) (i:num->complex).
           !(x:complex).
               (poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                (p:(complex)list)
               (q:(complex)list))
               (x:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)
               ==> (?(n:num).
                        (n:num) < (N:num) /\
                        (x:complex) = (i:num->complex) (n:num))) [20] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "N2:num")
     (X_CHOOSE_TAC (parse_term "i2:num->complex")))),2;
  (?(N:num) (i:num->complex).
       !(x:complex).
           (poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)
           ==> (?(n:num).
                    (n:num) < (N:num) /\
                    (x:complex) = (i:num->complex) (n:num))) /\
  (?(N:num) (i:num->complex).
       !(x:complex).
           (poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)
           ==> (?(n:num).
                    (n:num) < (N:num) /\
                    (x:complex) = (i:num->complex) (n:num)))
  ==> (?(N:num) (i:num->complex).
           !(x:complex).
               (poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                (p:(complex)list)
               (q:(complex)list))
               (x:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)
               ==> (?(n:num).
                        (n:num) < (N:num) /\
                        (x:complex) = (i:num->complex) (n:num))) [21]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN MP_TAC)),20;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [POLY_ROOTS_FINITE]),21;
|miz}));;

let POLY_ENTIRE = Miz3_inline.prove
 (`!p q. (poly (p ** q) = poly []) <=>
         (poly p = poly []) \/ (poly q = poly [])`,
  ("@binding:Complex/cpoly.ml:302:4:POLY_ENTIRE:0", {miz|!(p:(complex)list) (q:(complex)list).
    ((poly:(complex)list->complex->complex)
     ((poly_mul:(complex)list->(complex)list->(complex)list)
      (p:(complex)list)
     (q:(complex)list)) =
     (poly:(complex)list->complex->complex) []) =
    ((poly:(complex)list->complex->complex) (p:(complex)list) =
     (poly:(complex)list->complex->complex) [] \/
     (poly:(complex)list->complex->complex) (q:(complex)list) =
     (poly:(complex)list->complex->complex) []) [1]
proof
  let p q be (complex)list;
  (poly:(complex)list->complex->complex)
  ((poly_mul:(complex)list->(complex)list->(complex)list)
   (p:(complex)list)
  (q:(complex)list)) =
  (poly:(complex)list->complex->complex) []
  ==> (poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) [] \/
      (poly:(complex)list->complex->complex) (q:(complex)list) =
      (poly:(complex)list->complex->complex) [] [2]
    by MESON_TAC [POLY_ENTIRE_LEMMA];
  (!(x:complex).
       (poly:(complex)list->complex->complex) (p:(complex)list)
       (x:complex) =
       (poly:(complex)list->complex->complex) [] (x:complex))
  ==> (!(x:complex).
           (complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex))
           ((poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex)) =
           (poly:(complex)list->complex->complex) [] (x:complex)) [3]
  proof
    assume !(x:complex).
               (poly:(complex)list->complex->complex) (p:(complex)list)
               (x:complex) =
               (poly:(complex)list->complex->complex) [] (x:complex) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; poly]),4;
  (!(x:complex).
       (poly:(complex)list->complex->complex) (q:(complex)list)
       (x:complex) =
       (poly:(complex)list->complex->complex) [] (x:complex))
  ==> (!(x:complex).
           (complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex))
           ((poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex)) =
           (poly:(complex)list->complex->complex) [] (x:complex)) [5]
  proof
    assume !(x:complex).
               (poly:(complex)list->complex->complex) (q:(complex)list)
               (x:complex) =
               (poly:(complex)list->complex->complex) [] (x:complex) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; poly]),6;
  (!(x:complex).
       (poly:(complex)list->complex->complex) (p:(complex)list)
       (x:complex) =
       (poly:(complex)list->complex->complex) [] (x:complex)) \/
  (!(x:complex).
       (poly:(complex)list->complex->complex) (q:(complex)list)
       (x:complex) =
       (poly:(complex)list->complex->complex) [] (x:complex))
  ==> (!(x:complex).
           (complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex))
           ((poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex)) =
           (poly:(complex)list->complex->complex) [] (x:complex)) [7]
    by MIZ3_HOL_BRANCHES [] 2 (STRIP_TAC),3,5;
  (poly:(complex)list->complex->complex) (p:(complex)list) =
  (poly:(complex)list->complex->complex) [] \/
  (poly:(complex)list->complex->complex) (q:(complex)list) =
  (poly:(complex)list->complex->complex) []
  ==> (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       (p:(complex)list)
      (q:(complex)list)) =
      (poly:(complex)list->complex->complex) [] [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_MUL]),7;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,8;
|miz}));;

let POLY_MUL_LCANCEL = Miz3_inline.prove
 (`!p q r. (poly (p ** q) = poly (p ** r)) <=>
           (poly p = poly []) \/ (poly q = poly r)`,
  ("@binding:Complex/cpoly.ml:311:4:POLY_MUL_LCANCEL:0", {miz|!(p:(complex)list) (q:(complex)list) (r:(complex)list).
    ((poly:(complex)list->complex->complex)
     ((poly_mul:(complex)list->(complex)list->(complex)list)
      (p:(complex)list)
     (q:(complex)list)) =
     (poly:(complex)list->complex->complex)
     ((poly_mul:(complex)list->(complex)list->(complex)list)
      (p:(complex)list)
     (r:(complex)list))) =
    ((poly:(complex)list->complex->complex) (p:(complex)list) =
     (poly:(complex)list->complex->complex) [] \/
     (poly:(complex)list->complex->complex) (q:(complex)list) =
     (poly:(complex)list->complex->complex) (r:(complex)list)) [1]
proof
  !(p:(complex)list) (q:(complex)list) (r:(complex)list).
      ((poly:(complex)list->complex->complex) (p:(complex)list) =
       (poly:(complex)list->complex->complex) [] \/
       (poly:(complex)list->complex->complex)
       ((poly_add:(complex)list->(complex)list->(complex)list)
        (q:(complex)list)
       ((poly_neg:(complex)list->(complex)list) (r:(complex)list))) =
       (poly:(complex)list->complex->complex) []) =
      ((poly:(complex)list->complex->complex)
       ((poly_add:(complex)list->(complex)list->(complex)list)
        (p:(complex)list)
       ((poly_neg:(complex)list->(complex)list) [])) =
       (poly:(complex)list->complex->complex) [] \/
       (poly:(complex)list->complex->complex)
       ((poly_add:(complex)list->(complex)list->(complex)list)
        (q:(complex)list)
       ((poly_neg:(complex)list->(complex)list) (r:(complex)list))) =
       (poly:(complex)list->complex->complex) []) [2]
    by exec_tactic "let lemma1 =\n  prove\n    ((parse_term\n        \"!(p:(complex)list) (q:(complex)list).\\n    ((poly:(complex)list->complex->complex)\\n     ((poly_add:(complex)list->(complex)list->(complex)list)\\n      (p:(complex)list)\\n     ((poly_neg:(complex)list->(complex)list) (q:(complex)list))) =\\n     (poly:(complex)list->complex->complex) []) =\\n    (poly:(complex)list->complex->complex) (p:(complex)list) =\\n    (poly:(complex)list->complex->complex) (q:(complex)list)\"),\n      (then_ (REWRITE_TAC [FUN_EQ_THM; POLY_ADD; POLY_NEG; poly])\n         (REWRITE_TAC\n            [SIMPLE_COMPLEX_ARITH\n               (parse_term\n                  \"((complex_add:complex->complex->complex) (p:complex)\\n ((complex_neg:complex->complex) (q:complex)) =\\n (Cx:real->complex) ((real_of_num:num->real)0)) =\\n(p:complex) =\\n(q:complex)\")]))) in\nREWRITE_TAC [lemma1]";
  !(p:(complex)list) (q:(complex)list) (r:(complex)list).
      ((poly:(complex)list->complex->complex)
       ((poly_add:(complex)list->(complex)list->(complex)list)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (p:(complex)list)
        (q:(complex)list))
       ((poly_neg:(complex)list->(complex)list)
       ((poly_mul:(complex)list->(complex)list->(complex)list)
        (p:(complex)list)
       (r:(complex)list)))) =
       (poly:(complex)list->complex->complex) []) =
      ((poly:(complex)list->complex->complex)
       ((poly_add:(complex)list->(complex)list->(complex)list)
        (p:(complex)list)
       ((poly_neg:(complex)list->(complex)list) [])) =
       (poly:(complex)list->complex->complex) [] \/
       (poly:(complex)list->complex->complex)
       ((poly_add:(complex)list->(complex)list->(complex)list)
        (q:(complex)list)
       ((poly_neg:(complex)list->(complex)list) (r:(complex)list))) =
       (poly:(complex)list->complex->complex) []) [3]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma2 =\n  prove\n    ((parse_term\n        \"!(p:(complex)list) (q:(complex)list) (r:(complex)list).\\n    (poly:(complex)list->complex->complex)\\n    ((poly_add:(complex)list->(complex)list->(complex)list)\\n     ((poly_mul:(complex)list->(complex)list->(complex)list)\\n      (p:(complex)list)\\n     (q:(complex)list))\\n    ((poly_neg:(complex)list->(complex)list)\\n    ((poly_mul:(complex)list->(complex)list->(complex)list) (p:(complex)list)\\n    (r:(complex)list)))) =\\n    (poly:(complex)list->complex->complex)\\n    ((poly_mul:(complex)list->(complex)list->(complex)list) (p:(complex)list)\\n    ((poly_add:(complex)list->(complex)list->(complex)list) (q:(complex)list)\\n    ((poly_neg:(complex)list->(complex)list) (r:(complex)list))))\"),\n      (then_ (REWRITE_TAC [FUN_EQ_THM; POLY_ADD; POLY_NEG; POLY_MUL])\n         SIMPLE_COMPLEX_ARITH_TAC)) in\nREWRITE_TAC [lemma2; POLY_ENTIRE]"),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma1 =\n  prove\n    ((parse_term\n        \"!(p:(complex)list) (q:(complex)list).\\n    ((poly:(complex)list->complex->complex)\\n     ((poly_add:(complex)list->(complex)list->(complex)list)\\n      (p:(complex)list)\\n     ((poly_neg:(complex)list->(complex)list) (q:(complex)list))) =\\n     (poly:(complex)list->complex->complex) []) =\\n    (poly:(complex)list->complex->complex) (p:(complex)list) =\\n    (poly:(complex)list->complex->complex) (q:(complex)list)\"),\n      (then_ (REWRITE_TAC [FUN_EQ_THM; POLY_ADD; POLY_NEG; poly])\n         (REWRITE_TAC\n            [SIMPLE_COMPLEX_ARITH\n               (parse_term\n                  \"((complex_add:complex->complex->complex) (p:complex)\\n ((complex_neg:complex->complex) (q:complex)) =\\n (Cx:real->complex) ((real_of_num:num->real)0)) =\\n(p:complex) =\\n(q:complex)\")]))) in\nONCE_REWRITE_TAC [GSYM lemma1]"),3;
|miz}));;

let POLY_EXP_EQ_0 = Miz3_inline.prove
 (`!p n. (poly (p exp n) = poly []) <=> (poly p = poly []) /\ ~(n = 0)`,
  ("@binding:Complex/cpoly.ml:326:4:POLY_EXP_EQ_0:0", {miz|!(p:(complex)list) (n:num).
    ((poly:(complex)list->complex->complex)
     ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
     (n:num)) =
     (poly:(complex)list->complex->complex) []) =
    ((poly:(complex)list->complex->complex) (p:(complex)list) =
     (poly:(complex)list->complex->complex) [] /\
     ~((n:num) = 0)) [1]
proof
  let p be (complex)list;
  let n be num;
  !(x:complex).
      ((poly:(complex)list->complex->complex)
       ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
       (n:num))
       (x:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)) =
      ((poly:(complex)list->complex->complex) (p:(complex)list)
       (x:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0) /\
       ~((n:num) = 0)) [2]
  proof
    let x be complex;
    ((poly:(complex)list->complex->complex)
     ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list) 0)
     (x:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0)) =
    ((poly:(complex)list->complex->complex) (p:(complex)list)
     (x:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0) /\
     ~(0 = 0)) [3] by REWRITE_TAC
  [poly_exp;
  poly;
  COMPLEX_MUL_RZERO;
  COMPLEX_ADD_RID;
  CX_INJ;
  REAL_OF_NUM_EQ;
  ARITH;
  NOT_SUC];
    !(n:num).
        ((poly:(complex)list->complex->complex)
         ((poly_exp:(complex)list->num->(complex)list)
          (p:(complex)list)
         (n:num))
         (x:complex) =
         (Cx:real->complex) ((real_of_num:num->real)0)) =
        ((poly:(complex)list->complex->complex) (p:(complex)list)
         (x:complex) =
         (Cx:real->complex) ((real_of_num:num->real)0) /\
         ~((n:num) = 0))
        ==> ((poly:(complex)list->complex->complex)
             ((poly_exp:(complex)list->num->(complex)list)
              (p:(complex)list)
             ((SUC:num->num) (n:num)))
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) =
            ((poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0) /\
             ~((SUC:num->num) (n:num) = 0)) [4]
    proof
      let n be num;
      assume ((poly:(complex)list->complex->complex)
              ((poly_exp:(complex)list->num->(complex)list)
               (p:(complex)list)
              (n:num))
              (x:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0)) =
             ((poly:(complex)list->complex->complex) (p:(complex)list)
              (x:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0) /\
              ~((n:num) = 0)) [5];
      ((poly:(complex)list->complex->complex) (p:(complex)list)
       (x:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0) \/
       (poly:(complex)list->complex->complex) (p:(complex)list)
       (x:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0) /\
       ~((n:num) = 0)) =
      (poly:(complex)list->complex->complex) (p:(complex)list)
      (x:complex) =
      (Cx:real->complex) ((real_of_num:num->real)0) [6]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC TAUT),5;
      ((poly:(complex)list->complex->complex)
       ((poly_mul:(complex)list->(complex)list->(complex)list)
        (p:(complex)list)
       ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
       (n:num)))
       (x:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)) =
      (poly:(complex)list->complex->complex) (p:(complex)list)
      (x:complex) =
      (Cx:real->complex) ((real_of_num:num->real)0) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [POLY_MUL; poly; COMPLEX_ENTIRE]),5,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [poly_exp;
  poly;
  COMPLEX_MUL_RZERO;
  COMPLEX_ADD_RID;
  CX_INJ;
  REAL_OF_NUM_EQ;
  ARITH;
  NOT_SUC]),5,7;
    !(n:num).
        ((poly:(complex)list->complex->complex)
         ((poly_exp:(complex)list->num->(complex)list)
          (p:(complex)list)
         (n:num))
         (x:complex) =
         (Cx:real->complex) ((real_of_num:num->real)0)) =
        ((poly:(complex)list->complex->complex) (p:(complex)list)
         (x:complex) =
         (Cx:real->complex) ((real_of_num:num->real)0) /\
         ~((n:num) = 0)) [8] by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),8;
  (\(x:complex).
       (poly:(complex)list->complex->complex)
       ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
       (n:num))
       (x:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)) =
  (\(x:complex).
       (poly:(complex)list->complex->complex) (p:(complex)list)
       (x:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0) /\
       ~((n:num) = 0)) [9] by MIZ3_HOL_BRANCHES [] 1 (ABS_TAC),2;
  (!(x:complex).
       (poly:(complex)list->complex->complex)
       ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
       (n:num))
       (x:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)) =
  (!(x:complex).
       (poly:(complex)list->complex->complex) (p:(complex)list)
       (x:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0) /\
       ~((n:num) = 0)) [10] by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),9;
  (!(x:complex).
       (poly:(complex)list->complex->complex)
       ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
       (n:num))
       (x:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)) =
  ((!(x:complex).
        (poly:(complex)list->complex->complex) (p:(complex)list)
        (x:complex) =
        (Cx:real->complex) ((real_of_num:num->real)0)) /\
   ~((n:num) = 0)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_AND_FORALL_THM]),10;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; poly]),11;
|miz}));;

let POLY_PRIME_EQ_0 = Miz3_inline.prove
 (`!a. ~(poly [a ; Cx(&1)] = poly [])`,
  ("@binding:Complex/cpoly.ml:336:4:POLY_PRIME_EQ_0:0", {miz|!(a:complex).
    ~((poly:(complex)list->complex->complex)
      [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)] =
      (poly:(complex)list->complex->complex) []) [1]
proof
  let a be complex;
  (complex_add:complex->complex->complex) (a:complex)
  ((complex_mul:complex->complex->complex)
   ((complex_sub:complex->complex->complex)
    ((Cx:real->complex) ((real_of_num:num->real)1))
   (a:complex))
  ((complex_add:complex->complex->complex)
   ((Cx:real->complex) ((real_of_num:num->real)1))
  ((complex_mul:complex->complex->complex)
   ((complex_sub:complex->complex->complex)
    ((Cx:real->complex) ((real_of_num:num->real)1))
   (a:complex))
  ((Cx:real->complex) ((real_of_num:num->real)0))))) =
  (Cx:real->complex) ((real_of_num:num->real)0)
  ==> (F:bool) [2] by SIMPLE_COMPLEX_ARITH_TAC;
  ~(!(x:complex).
        (complex_add:complex->complex->complex) (a:complex)
        ((complex_mul:complex->complex->complex) (x:complex)
        ((complex_add:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)1))
        ((complex_mul:complex->complex->complex) (x:complex)
        ((Cx:real->complex) ((real_of_num:num->real)0))))) =
        (Cx:real->complex) ((real_of_num:num->real)0)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "(complex_sub:complex->complex->complex)\n((Cx:real->complex) ((real_of_num:num->real)1))\n(a:complex)")))),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; poly]),3;
|miz}));;

let POLY_EXP_PRIME_EQ_0 = Miz3_inline.prove
 (`!a n. ~(poly ([a ; Cx(&1)] exp n) = poly [])`,
  ("@binding:Complex/cpoly.ml:342:4:POLY_EXP_PRIME_EQ_0:0", {miz|!(a:complex) (n:num).
    ~((poly:(complex)list->complex->complex)
      ((poly_exp:(complex)list->num->(complex)list)
       [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
      (n:num)) =
      (poly:(complex)list->complex->complex) []) [1] by MESON_TAC [POLY_EXP_EQ_0; POLY_PRIME_EQ_0];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Can also prove a more "constructive" notion of polynomial being trivial.  *)
(* ------------------------------------------------------------------------- *)

let POLY_ZERO_LEMMA = Miz3_inline.prove
 (`!h t. (poly (CONS h t) = poly []) ==> (h = Cx(&0)) /\ (poly t = poly [])`,
  ("@binding:Complex/cpoly.ml:350:4:POLY_ZERO_LEMMA:0", {miz|!(h:complex) (t:(complex)list).
    (poly:(complex)list->complex->complex)
    ((CONS:complex->(complex)list->(complex)list) (h:complex)
    (t:(complex)list)) =
    (poly:(complex)list->complex->complex) []
    ==> (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        (poly:(complex)list->complex->complex) (t:(complex)list) =
        (poly:(complex)list->complex->complex) [] [1]
proof
  let h be complex;
  let t be (complex)list;
  (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
  ==> (!(x:complex).
           (complex_add:complex->complex->complex) (h:complex)
           ((complex_mul:complex->complex->complex) (x:complex)
           ((poly:(complex)list->complex->complex) (t:(complex)list)
           (x:complex))) =
           (Cx:real->complex) ((real_of_num:num->real)0))
  ==> (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
      (!(x:complex).
           (poly:(complex)list->complex->complex) (t:(complex)list)
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)) [2]
  proof
    assume (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [3];
    !(N:num) (i:num->complex).
        (!(x:complex).
             (poly:(complex)list->complex->complex) (t:(complex)list)
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)
             ==> (?(n:num).
                      (n:num) < (N:num) /\
                      (x:complex) = (i:num->complex) (n:num)))
        ==> ~(!(x:complex).
                  (complex_mul:complex->complex->complex) (x:complex)
                  ((poly:(complex)list->complex->complex)
                   (t:(complex)list)
                  (x:complex)) =
                  (Cx:real->complex) ((real_of_num:num->real)0)) [4]
    proof
      let N be num;
      let i be num->complex;
      assume !(x:complex).
                 (poly:(complex)list->complex->complex)
                 (t:(complex)list)
                 (x:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)
                 ==> (?(n:num).
                          (n:num) < (N:num) /\
                          (x:complex) = (i:num->complex) (n:num)) [5];
      !(a:real).
          (!(x:complex).
               (poly:(complex)list->complex->complex) (t:(complex)list)
               (x:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)
               ==> (real_lt:real->real->bool)
                   ((complex_norm:complex->real) (x:complex))
                   (a:real))
          ==> ~(!(x:complex).
                    (complex_mul:complex->complex->complex) (x:complex)
                    ((poly:(complex)list->complex->complex)
                     (t:(complex)list)
                    (x:complex)) =
                    (Cx:real->complex) ((real_of_num:num->real)0)) [6]
      proof
        let a be real;
        assume !(x:complex).
                 (poly:(complex)list->complex->complex)
                 (t:(complex)list)
                 (x:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)
                 ==> (real_lt:real->real->bool)
                     ((complex_norm:complex->real) (x:complex))
                     (a:real) [7];
        ~((real_add:real->real->real) ((real_abs:real->real) (a:real))
          ((real_of_num:num->real)1) =
          (real_of_num:num->real)0) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),3,5,7;
        ~((Cx:real->complex)
          ((real_add:real->real->real) ((real_abs:real->real) (a:real))
          ((real_of_num:num->real)1)) =
          (Cx:real->complex) ((real_of_num:num->real)0)) [9]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [CX_INJ]),3,5,7,8;
        ~(real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_add:real->real->real) ((real_abs:real->real) (a:real))
         ((real_of_num:num->real)1)))
         (a:real) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),3,5,7;
        (real_lt:real->real->bool)
        ((complex_norm:complex->real)
        ((Cx:real->complex)
        ((real_add:real->real->real) ((real_abs:real->real) (a:real))
        ((real_of_num:num->real)1))))
        (a:real)
        ==> (F:bool) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_CX]),3,5,7,10;
        ~((poly:(complex)list->complex->complex) (t:(complex)list)
          ((Cx:real->complex)
          ((real_add:real->real->real) ((real_abs:real->real) (a:real))
          ((real_of_num:num->real)1))) =
          (Cx:real->complex) ((real_of_num:num->real)0)) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (ASSUME
           (parse_term
              "!(x:complex).\n    (poly:(complex)list->complex->complex) (t:(complex)list) (x:complex) =\n    (Cx:real->complex) ((real_of_num:num->real)0)\n    ==> (real_lt:real->real->bool) ((complex_norm:complex->real) (x:complex))\n        (a:real)"))))),3,5,7,11;
        ~((Cx:real->complex)
          ((real_add:real->real->real) ((real_abs:real->real) (a:real))
          ((real_of_num:num->real)1)) =
          (Cx:real->complex) ((real_of_num:num->real)0)) /\
        ~((poly:(complex)list->complex->complex) (t:(complex)list)
          ((Cx:real->complex)
          ((real_add:real->real->real) ((real_abs:real->real) (a:real))
          ((real_of_num:num->real)1))) =
          (Cx:real->complex) ((real_of_num:num->real)0)) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,5,7,9,12;
        (complex_mul:complex->complex->complex)
        ((Cx:real->complex)
        ((real_add:real->real->real) ((real_abs:real->real) (a:real))
        ((real_of_num:num->real)1)))
        ((poly:(complex)list->complex->complex) (t:(complex)list)
        ((Cx:real->complex)
        ((real_add:real->real->real) ((real_abs:real->real) (a:real))
        ((real_of_num:num->real)1)))) =
        (Cx:real->complex) ((real_of_num:num->real)0)
        ==> (F:bool) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COMPLEX_ENTIRE; DE_MORGAN_THM]),3,5,7,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "Cx(abs(a) + &1)")))),3,5,7,14;
      (?(a:real).
           !(x:complex).
               (poly:(complex)list->complex->complex) (t:(complex)list)
               (x:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)
               ==> (real_lt:real->real->bool)
                   ((complex_norm:complex->real) (x:complex))
                   (a:real))
      ==> ~(!(x:complex).
                (complex_mul:complex->complex->complex) (x:complex)
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                (x:complex)) =
                (Cx:real->complex) ((real_of_num:num->real)0)) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "a:real"))),3,5,6;
      ((!(x:complex).
            (\(x:complex).
                 (poly:(complex)list->complex->complex)
                 (t:(complex)list)
                 (x:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
            (x:complex)
            ==> (?(n:num).
                     (n:num) < (N:num) /\
                     (x:complex) = (i:num->complex) (n:num)))
       ==> (?(a:real).
                !(x:complex).
                    (\(x:complex).
                         (poly:(complex)list->complex->complex)
                         (t:(complex)list)
                         (x:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0))
                    (x:complex)
                    ==> (real_lt:real->real->bool)
                        ((complex_norm:complex->real) (x:complex))
                        (a:real)))
      ==> ~(!(x:complex).
                (complex_mul:complex->complex->complex) (x:complex)
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                (x:complex)) =
                (Cx:real->complex) ((real_of_num:num->real)0)) [16]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [])),3,5,15;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "i:num->complex";
     parse_term "N:num";
     parse_term "\\x. poly t x = Cx(&0)"] FINITE_LEMMA)),3,5,16;
    (?(N:num) (i:num->complex).
         !(x:complex).
             (poly:(complex)list->complex->complex) (t:(complex)list)
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)
             ==> (?(n:num).
                      (n:num) < (N:num) /\
                      (x:complex) = (i:num->complex) (n:num)))
    ==> ~(!(x:complex).
              (complex_mul:complex->complex->complex) (x:complex)
              ((poly:(complex)list->complex->complex) (t:(complex)list)
              (x:complex)) =
              (Cx:real->complex) ((real_of_num:num->real)0)) [17] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "N:num")
     (X_CHOOSE_TAC (parse_term "i:num->complex")))),3,4;
    ~(!(x:complex).
          (poly:(complex)list->complex->complex) (t:(complex)list)
          (x:complex) =
          (Cx:real->complex) ((real_of_num:num->real)0))
    ==> ~(!(x:complex).
              (complex_mul:complex->complex->complex) (x:complex)
              ((poly:(complex)list->complex->complex) (t:(complex)list)
              (x:complex)) =
              (Cx:real->complex) ((real_of_num:num->real)0)) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let lemma = REWRITE_RULE [FUN_EQ_THM; poly] POLY_ROOTS_FINITE in\nDISCH_THEN ((o) MP_TAC (REWRITE_RULE [lemma]))"),3,17;
    (!(x:complex).
         (complex_mul:complex->complex->complex) (x:complex)
         ((poly:(complex)list->complex->complex) (t:(complex)list)
         (x:complex)) =
         (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (!(x:complex).
             (poly:(complex)list->complex->complex) (t:(complex)list)
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC CONTRAPOS_CONV),3,18;
    (!(x:complex).
         (complex_add:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)0))
         ((complex_mul:complex->complex->complex) (x:complex)
         ((poly:(complex)list->complex->complex) (t:(complex)list)
         (x:complex))) =
         (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (!(x:complex).
             (poly:(complex)list->complex->complex) (t:(complex)list)
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [COMPLEX_ADD_LID]),3,19;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,20;
  ~((h:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
  ==> (!(x:complex).
           (complex_add:complex->complex->complex) (h:complex)
           ((complex_mul:complex->complex->complex) (x:complex)
           ((poly:(complex)list->complex->complex) (t:(complex)list)
           (x:complex))) =
           (Cx:real->complex) ((real_of_num:num->real)0))
  ==> (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
      (!(x:complex).
           (poly:(complex)list->complex->complex) (t:(complex)list)
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)) [21]
  proof
    assume ~((h:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [22];
    ~((h:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (complex_add:complex->complex->complex) (h:complex)
        ((complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)0))
        ((poly:(complex)list->complex->complex) (t:(complex)list)
        ((Cx:real->complex) ((real_of_num:num->real)0)))) =
        (Cx:real->complex) ((real_of_num:num->real)0)
    ==> (F:bool) [23] from SIMPLE_COMPLEX_ARITH_TAC;
    (complex_add:complex->complex->complex) (h:complex)
    ((complex_mul:complex->complex->complex)
     ((Cx:real->complex) ((real_of_num:num->real)0))
    ((poly:(complex)list->complex->complex) (t:(complex)list)
    ((Cx:real->complex) ((real_of_num:num->real)0)))) =
    (Cx:real->complex) ((real_of_num:num->real)0)
    ==> (F:bool) [24]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),22,23;
    ~(!(x:complex).
          (complex_add:complex->complex->complex) (h:complex)
          ((complex_mul:complex->complex->complex) (x:complex)
          ((poly:(complex)list->complex->complex) (t:(complex)list)
          (x:complex))) =
          (Cx:real->complex) ((real_of_num:num->real)0)) [25]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "Cx(&0)")))),22,24;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),22,25;
  (!(x:complex).
       (complex_add:complex->complex->complex) (h:complex)
       ((complex_mul:complex->complex->complex) (x:complex)
       ((poly:(complex)list->complex->complex) (t:(complex)list)
       (x:complex))) =
       (Cx:real->complex) ((real_of_num:num->real)0))
  ==> (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
      (!(x:complex).
           (poly:(complex)list->complex->complex) (t:(complex)list)
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)) [26]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "h = Cx(&0)")),2,21;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; poly]),26;
|miz}));;

let POLY_ZERO = Miz3_inline.prove
 (`!p. (poly p = poly []) <=> ALL (\c. c = Cx(&0)) p`,
  ("@binding:Complex/cpoly.ml:371:4:POLY_ZERO:0", {miz|!(p:(complex)list).
    ((poly:(complex)list->complex->complex) (p:(complex)list) =
     (poly:(complex)list->complex->complex) []) =
    (ALL:(complex->bool)->(complex)list->bool)
    (\(c:complex).
         (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    (p:(complex)list) [1]
proof
  ((poly:(complex)list->complex->complex) [] =
   (poly:(complex)list->complex->complex) []) =
  (ALL:(complex->bool)->(complex)list->bool)
  (\(c:complex).
       (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
  [] [2] by ASM_REWRITE_TAC [ALL];
  !(h:complex) (t:(complex)list).
      ((poly:(complex)list->complex->complex) (t:(complex)list) =
       (poly:(complex)list->complex->complex) []) =
      (ALL:(complex->bool)->(complex)list->bool)
      (\(c:complex).
           (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
      (t:(complex)list)
      ==> ((poly:(complex)list->complex->complex)
           ((CONS:complex->(complex)list->(complex)list) (h:complex)
           (t:(complex)list)) =
           (poly:(complex)list->complex->complex) []) =
          (ALL:(complex->bool)->(complex)list->bool)
          (\(c:complex).
               (c:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
          ((CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list)) [3]
  proof
    let h be complex;
    let t be (complex)list;
    assume ((poly:(complex)list->complex->complex) (t:(complex)list) =
            (poly:(complex)list->complex->complex) []) =
           (ALL:(complex->bool)->(complex)list->bool)
           (\(c:complex).
                (c:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0))
           (t:(complex)list) [4];
    (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
    (poly:(complex)list->complex->complex) (t:(complex)list) =
    (poly:(complex)list->complex->complex) []
    ==> (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        (ALL:(complex->bool)->(complex)list->bool)
        (\(c:complex).
             (c:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0))
        (t:(complex)list) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    (poly:(complex)list->complex->complex)
    ((CONS:complex->(complex)list->(complex)list) (h:complex)
    (t:(complex)list)) =
    (poly:(complex)list->complex->complex) []
    ==> (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        (ALL:(complex->bool)->(complex)list->bool)
        (\(c:complex).
             (c:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0))
        (t:(complex)list) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP POLY_ZERO_LEMMA))),4,5;
    (poly:(complex)list->complex->complex) (t:(complex)list) =
    (poly:(complex)list->complex->complex) []
    ==> (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
    ==> (poly:(complex)list->complex->complex)
        ((CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list)) =
        (poly:(complex)list->complex->complex) [] [7]
    proof
      assume (poly:(complex)list->complex->complex) (t:(complex)list) =
             (poly:(complex)list->complex->complex) [] [8];
      assume (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [9];
      !(x:complex).
          (complex_add:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)0))
          ((complex_mul:complex->complex->complex) (x:complex)
          ((Cx:real->complex) ((real_of_num:num->real)0))) =
          (Cx:real->complex) ((real_of_num:num->real)0) [10]
        by MIZ3_HOL_CONTEXT [""; ""] (SIMPLE_COMPLEX_ARITH_TAC),9,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [FUN_EQ_THM; poly]),9,8,10;
    (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
    (poly:(complex)list->complex->complex) (t:(complex)list) =
    (poly:(complex)list->complex->complex) []
    ==> (poly:(complex)list->complex->complex)
        ((CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list)) =
        (poly:(complex)list->complex->complex) [] [11]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),7;
    (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
    (ALL:(complex->bool)->(complex)list->bool)
    (\(c:complex).
         (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    (t:(complex)list)
    ==> (poly:(complex)list->complex->complex)
        ((CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list)) =
        (poly:(complex)list->complex->complex) [] [12]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) SUBST1_TAC SYM)),4,11;
    ((poly:(complex)list->complex->complex)
     ((CONS:complex->(complex)list->(complex)list) (h:complex)
     (t:(complex)list)) =
     (poly:(complex)list->complex->complex) []) =
    ((h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
     (ALL:(complex->bool)->(complex)list->bool)
     (\(c:complex).
          (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
     (t:(complex)list)) [13] by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),4,6,12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ALL]),4,13;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basics of divisibility.                                                   *)
(* ------------------------------------------------------------------------- *)

let divides = new_definition
  `p1 divides p2 <=> ?q. poly p2 = poly (p1 ** q)`;;

let POLY_PRIMES = Miz3_inline.prove
 (`!a p q. [a; Cx(&1)] divides (p ** q) <=>
           [a; Cx(&1)] divides p \/ [a; Cx(&1)] divides q`,
  ("@binding:Complex/cpoly.ml:385:4:POLY_PRIMES:0", {miz|!(a:complex) (p:(complex)list) (q:(complex)list).
    (poly_divides:(complex)list->(complex)list->bool)
    [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     (p:(complex)list)
    (q:(complex)list)) =
    ((poly_divides:(complex)list->(complex)list->bool)
     [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
     (p:(complex)list) \/
     (poly_divides:(complex)list->(complex)list->bool)
     [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
     (q:(complex)list)) [1]
proof
  !(p:(complex)list) (q:(complex)list) (a:complex).
      (poly_divides:(complex)list->(complex)list->bool)
      [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       (p:(complex)list)
      (q:(complex)list)) =
      ((poly_divides:(complex)list->(complex)list->bool)
       [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
       (p:(complex)list) \/
       (poly_divides:(complex)list->(complex)list->bool)
       [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
       (q:(complex)list)) [2]
  proof
    let p q be (complex)list;
    let a be complex;
    !(r:(complex)list).
        (complex_mul:complex->complex->complex)
        ((poly:(complex)list->complex->complex) (p:(complex)list)
        ((complex_neg:complex->complex) (a:complex)))
        ((poly:(complex)list->complex->complex) (q:(complex)list)
        ((complex_neg:complex->complex) (a:complex))) =
        (complex_mul:complex->complex->complex)
        ((complex_add:complex->complex->complex) (a:complex)
        ((complex_neg:complex->complex) (a:complex)))
        ((poly:(complex)list->complex->complex) (r:(complex)list)
        ((complex_neg:complex->complex) (a:complex)))
        ==> (?(q:(complex)list).
                 !(x:complex).
                     (poly:(complex)list->complex->complex)
                     (p:(complex)list)
                     (x:complex) =
                     (complex_mul:complex->complex->complex)
                     ((complex_add:complex->complex->complex)
                      (a:complex)
                     (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (q:(complex)list)
                     (x:complex))) \/
            (?(q':(complex)list).
                 !(x:complex).
                     (poly:(complex)list->complex->complex)
                     (q:(complex)list)
                     (x:complex) =
                     (complex_mul:complex->complex->complex)
                     ((complex_add:complex->complex->complex)
                      (a:complex)
                     (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (q':(complex)list)
                     (x:complex))) [3]
    proof
      let r be (complex)list;
      (poly:(complex)list->complex->complex) (p:(complex)list)
      ((complex_neg:complex->complex) (a:complex)) =
      (Cx:real->complex) ((real_of_num:num->real)0)
      ==> (?(q:(complex)list).
               !(x:complex).
                   (poly:(complex)list->complex->complex)
                   (p:(complex)list)
                   (x:complex) =
                   (complex_mul:complex->complex->complex)
                   ((complex_add:complex->complex->complex) (a:complex)
                   (x:complex))
                   ((poly:(complex)list->complex->complex)
                    (q:(complex)list)
                   (x:complex))) \/
          (?(q':(complex)list).
               !(x:complex).
                   (poly:(complex)list->complex->complex)
                   (q:(complex)list)
                   (x:complex) =
                   (complex_mul:complex->complex->complex)
                   ((complex_add:complex->complex->complex) (a:complex)
                   (x:complex))
                   ((poly:(complex)list->complex->complex)
                    (q':(complex)list)
                   (x:complex))) [4]
      proof
        assume (poly:(complex)list->complex->complex) (p:(complex)list)
               ((complex_neg:complex->complex) (a:complex)) =
               (Cx:real->complex) ((real_of_num:num->real)0) [5];
        ?(q:(complex)list).
            !(x:complex).
                (poly:(complex)list->complex->complex)
                (p:(complex)list)
                (x:complex) =
                (complex_mul:complex->complex->complex)
                ((complex_add:complex->complex->complex) (a:complex)
                (x:complex))
                ((poly:(complex)list->complex->complex)
                 (q:(complex)list)
                (x:complex)) [6] by MIZ3_HOL_CONTEXT [""] (thenl_
  (then_
     (then_ (POP_ASSUM ((o) MP_TAC (REWRITE_RULE [POLY_LINEAR_DIVIDES])))
        (REWRITE_TAC [COMPLEX_NEG_NEG]))
     (DISCH_THEN
        (DISJ_CASES_THEN2 SUBST_ALL_TAC
           (X_CHOOSE_THEN (parse_term "s:complex list") SUBST_ALL_TAC))))
  [then_ (EXISTS_TAC (parse_term "[]:complex list"))
     (REWRITE_TAC [poly; COMPLEX_MUL_RZERO]);
  then_
    (then_ (then_ (EXISTS_TAC (parse_term "s:complex list")) GEN_TAC)
       (REWRITE_TAC [POLY_MUL; poly])) SIMPLE_COMPLEX_ARITH_TAC]),5;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISJ1_TAC),5,6;
      (poly:(complex)list->complex->complex) (q:(complex)list)
      ((complex_neg:complex->complex) (a:complex)) =
      (Cx:real->complex) ((real_of_num:num->real)0)
      ==> (?(q:(complex)list).
               !(x:complex).
                   (poly:(complex)list->complex->complex)
                   (p:(complex)list)
                   (x:complex) =
                   (complex_mul:complex->complex->complex)
                   ((complex_add:complex->complex->complex) (a:complex)
                   (x:complex))
                   ((poly:(complex)list->complex->complex)
                    (q:(complex)list)
                   (x:complex))) \/
          (?(q':(complex)list).
               !(x:complex).
                   (poly:(complex)list->complex->complex)
                   (q:(complex)list)
                   (x:complex) =
                   (complex_mul:complex->complex->complex)
                   ((complex_add:complex->complex->complex) (a:complex)
                   (x:complex))
                   ((poly:(complex)list->complex->complex)
                    (q':(complex)list)
                   (x:complex))) [7]
      proof
        assume (poly:(complex)list->complex->complex) (q:(complex)list)
               ((complex_neg:complex->complex) (a:complex)) =
               (Cx:real->complex) ((real_of_num:num->real)0) [8];
        ?(q':(complex)list).
            !(x:complex).
                (poly:(complex)list->complex->complex)
                (q:(complex)list)
                (x:complex) =
                (complex_mul:complex->complex->complex)
                ((complex_add:complex->complex->complex) (a:complex)
                (x:complex))
                ((poly:(complex)list->complex->complex)
                 (q':(complex)list)
                (x:complex)) [9] by MIZ3_HOL_CONTEXT [""] (thenl_
  (then_
     (then_ (POP_ASSUM ((o) MP_TAC (REWRITE_RULE [POLY_LINEAR_DIVIDES])))
        (REWRITE_TAC [COMPLEX_NEG_NEG]))
     (DISCH_THEN
        (DISJ_CASES_THEN2 SUBST_ALL_TAC
           (X_CHOOSE_THEN (parse_term "s:complex list") SUBST_ALL_TAC))))
  [then_ (EXISTS_TAC (parse_term "[]:complex list"))
     (REWRITE_TAC [poly; COMPLEX_MUL_RZERO]);
  then_
    (then_ (then_ (EXISTS_TAC (parse_term "s:complex list")) GEN_TAC)
       (REWRITE_TAC [POLY_MUL; poly])) SIMPLE_COMPLEX_ARITH_TAC]),8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISJ2_TAC),8,9;
      (poly:(complex)list->complex->complex) (p:(complex)list)
      ((complex_neg:complex->complex) (a:complex)) =
      (Cx:real->complex) ((real_of_num:num->real)0) \/
      (poly:(complex)list->complex->complex) (q:(complex)list)
      ((complex_neg:complex->complex) (a:complex)) =
      (Cx:real->complex) ((real_of_num:num->real)0)
      ==> (?(q:(complex)list).
               !(x:complex).
                   (poly:(complex)list->complex->complex)
                   (p:(complex)list)
                   (x:complex) =
                   (complex_mul:complex->complex->complex)
                   ((complex_add:complex->complex->complex) (a:complex)
                   (x:complex))
                   ((poly:(complex)list->complex->complex)
                    (q:(complex)list)
                   (x:complex))) \/
          (?(q':(complex)list).
               !(x:complex).
                   (poly:(complex)list->complex->complex)
                   (q:(complex)list)
                   (x:complex) =
                   (complex_mul:complex->complex->complex)
                   ((complex_add:complex->complex->complex) (a:complex)
                   (x:complex))
                   ((poly:(complex)list->complex->complex)
                    (q':(complex)list)
                   (x:complex))) [10]
        by MIZ3_HOL_BRANCHES [] 2 (DISCH_THEN DISJ_CASES_TAC),4,7;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [COMPLEX_ENTIRE; GSYM complex_sub; COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO]),10;
    (?(q':(complex)list).
         !(x:complex).
             (complex_mul:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex)) =
             (complex_mul:complex->complex->complex)
             ((complex_add:complex->complex->complex) (a:complex)
             (x:complex))
             ((poly:(complex)list->complex->complex) (q':(complex)list)
             (x:complex)))
    ==> (?(q:(complex)list).
             !(x:complex).
                 (poly:(complex)list->complex->complex)
                 (p:(complex)list)
                 (x:complex) =
                 (complex_mul:complex->complex->complex)
                 ((complex_add:complex->complex->complex) (a:complex)
                 (x:complex))
                 ((poly:(complex)list->complex->complex)
                  (q:(complex)list)
                 (x:complex))) \/
        (?(q':(complex)list).
             !(x:complex).
                 (poly:(complex)list->complex->complex)
                 (q:(complex)list)
                 (x:complex) =
                 (complex_mul:complex->complex->complex)
                 ((complex_add:complex->complex->complex) (a:complex)
                 (x:complex))
                 ((poly:(complex)list->complex->complex)
                  (q':(complex)list)
                 (x:complex))) [11]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "r:complex list")
     ((o) MP_TAC
        (SPEC (parse_term "(complex_neg:complex->complex) (a:complex)"))))),3;
    !(s:(complex)list).
        (!(x:complex).
             (poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex) =
             (complex_mul:complex->complex->complex)
             ((complex_add:complex->complex->complex) (a:complex)
             (x:complex))
             ((poly:(complex)list->complex->complex) (s:(complex)list)
             (x:complex)))
        ==> (?(q':(complex)list).
                 !(x:complex).
                     (complex_mul:complex->complex->complex)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (q:(complex)list)
                     (x:complex)) =
                     (complex_mul:complex->complex->complex)
                     ((complex_add:complex->complex->complex)
                      (a:complex)
                     (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (q':(complex)list)
                     (x:complex))) [12]
    proof
      let s be (complex)list;
      assume !(x:complex).
                 (poly:(complex)list->complex->complex)
                 (p:(complex)list)
                 (x:complex) =
                 (complex_mul:complex->complex->complex)
                 ((complex_add:complex->complex->complex) (a:complex)
                 (x:complex))
                 ((poly:(complex)list->complex->complex)
                  (s:(complex)list)
                 (x:complex)) [13];
      !(x:complex).
          (complex_mul:complex->complex->complex)
          ((complex_mul:complex->complex->complex)
           ((complex_add:complex->complex->complex) (a:complex)
           (x:complex))
          ((poly:(complex)list->complex->complex) (s:(complex)list)
          (x:complex)))
          ((poly:(complex)list->complex->complex) (q:(complex)list)
          (x:complex)) =
          (complex_mul:complex->complex->complex)
          ((complex_add:complex->complex->complex) (a:complex)
          (x:complex))
          ((poly:(complex)list->complex->complex)
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            (s:(complex)list)
           (q:(complex)list))
          (x:complex)) [14]
      proof
        let x be complex;
        (complex_mul:complex->complex->complex)
        ((complex_mul:complex->complex->complex)
         ((complex_add:complex->complex->complex) (a:complex)
         (x:complex))
        ((poly:(complex)list->complex->complex) (s:(complex)list)
        (x:complex)))
        ((poly:(complex)list->complex->complex) (q:(complex)list)
        (x:complex)) =
        (complex_mul:complex->complex->complex)
        ((complex_add:complex->complex->complex) (a:complex)
        (x:complex))
        ((complex_mul:complex->complex->complex)
         ((poly:(complex)list->complex->complex) (s:(complex)list)
         (x:complex))
        ((poly:(complex)list->complex->complex) (q:(complex)list)
        (x:complex))) [15]
          by MIZ3_HOL_CONTEXT [""] (SIMPLE_COMPLEX_ARITH_TAC),13;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [POLY_MUL]),13,15;
      ?(q':(complex)list).
          !(x:complex).
              (complex_mul:complex->complex->complex)
              ((complex_mul:complex->complex->complex)
               ((complex_add:complex->complex->complex) (a:complex)
               (x:complex))
              ((poly:(complex)list->complex->complex) (s:(complex)list)
              (x:complex)))
              ((poly:(complex)list->complex->complex) (q:(complex)list)
              (x:complex)) =
              (complex_mul:complex->complex->complex)
              ((complex_add:complex->complex->complex) (a:complex)
              (x:complex))
              ((poly:(complex)list->complex->complex)
               (q':(complex)list)
              (x:complex)) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "(poly_mul:(complex)list->(complex)list->(complex)list) (s:(complex)list)\n(q:(complex)list)")),13,14;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),13,16;
    !(s:(complex)list).
        (!(x:complex).
             (poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex) =
             (complex_mul:complex->complex->complex)
             ((complex_add:complex->complex->complex) (a:complex)
             (x:complex))
             ((poly:(complex)list->complex->complex) (s:(complex)list)
             (x:complex)))
        ==> (?(q':(complex)list).
                 !(x:complex).
                     (complex_mul:complex->complex->complex)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (q:(complex)list)
                     (x:complex)) =
                     (complex_mul:complex->complex->complex)
                     ((complex_add:complex->complex->complex)
                      (a:complex)
                     (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (q':(complex)list)
                     (x:complex))) [17]
    proof
      let s be (complex)list;
      assume !(x:complex).
                 (poly:(complex)list->complex->complex)
                 (q:(complex)list)
                 (x:complex) =
                 (complex_mul:complex->complex->complex)
                 ((complex_add:complex->complex->complex) (a:complex)
                 (x:complex))
                 ((poly:(complex)list->complex->complex)
                  (s:(complex)list)
                 (x:complex)) [18];
      !(x:complex).
          (complex_mul:complex->complex->complex)
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (x:complex))
          ((complex_mul:complex->complex->complex)
           ((complex_add:complex->complex->complex) (a:complex)
           (x:complex))
          ((poly:(complex)list->complex->complex) (s:(complex)list)
          (x:complex))) =
          (complex_mul:complex->complex->complex)
          ((complex_add:complex->complex->complex) (a:complex)
          (x:complex))
          ((poly:(complex)list->complex->complex)
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            (p:(complex)list)
           (s:(complex)list))
          (x:complex)) [19]
      proof
        let x be complex;
        (complex_mul:complex->complex->complex)
        ((poly:(complex)list->complex->complex) (p:(complex)list)
        (x:complex))
        ((complex_mul:complex->complex->complex)
         ((complex_add:complex->complex->complex) (a:complex)
         (x:complex))
        ((poly:(complex)list->complex->complex) (s:(complex)list)
        (x:complex))) =
        (complex_mul:complex->complex->complex)
        ((complex_add:complex->complex->complex) (a:complex)
        (x:complex))
        ((complex_mul:complex->complex->complex)
         ((poly:(complex)list->complex->complex) (p:(complex)list)
         (x:complex))
        ((poly:(complex)list->complex->complex) (s:(complex)list)
        (x:complex))) [20]
          by MIZ3_HOL_CONTEXT [""] (SIMPLE_COMPLEX_ARITH_TAC),18;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [POLY_MUL]),18,20;
      ?(q':(complex)list).
          !(x:complex).
              (complex_mul:complex->complex->complex)
              ((poly:(complex)list->complex->complex) (p:(complex)list)
              (x:complex))
              ((complex_mul:complex->complex->complex)
               ((complex_add:complex->complex->complex) (a:complex)
               (x:complex))
              ((poly:(complex)list->complex->complex) (s:(complex)list)
              (x:complex))) =
              (complex_mul:complex->complex->complex)
              ((complex_add:complex->complex->complex) (a:complex)
              (x:complex))
              ((poly:(complex)list->complex->complex)
               (q':(complex)list)
              (x:complex)) [21]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "(poly_mul:(complex)list->(complex)list->(complex)list) (p:(complex)list)\n(s:(complex)list)")),18,19;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),18,21;
    (?(q:(complex)list).
         !(x:complex).
             (poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex) =
             (complex_mul:complex->complex->complex)
             ((complex_add:complex->complex->complex) (a:complex)
             (x:complex))
             ((poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex))) \/
    (?(q':(complex)list).
         !(x:complex).
             (poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex) =
             (complex_mul:complex->complex->complex)
             ((complex_add:complex->complex->complex) (a:complex)
             (x:complex))
             ((poly:(complex)list->complex->complex) (q':(complex)list)
             (x:complex)))
    ==> (?(q':(complex)list).
             !(x:complex).
                 (complex_mul:complex->complex->complex)
                 ((poly:(complex)list->complex->complex)
                  (p:(complex)list)
                 (x:complex))
                 ((poly:(complex)list->complex->complex)
                  (q:(complex)list)
                 (x:complex)) =
                 (complex_mul:complex->complex->complex)
                 ((complex_add:complex->complex->complex) (a:complex)
                 (x:complex))
                 ((poly:(complex)list->complex->complex)
                  (q':(complex)list)
                 (x:complex))) [22]
      by MIZ3_HOL_BRANCHES [] 2 (DISCH_THEN (DISJ_CASES_THEN (X_CHOOSE_TAC (parse_term "s:complex list")))),12,17;
    (?(q':(complex)list).
         !(x:complex).
             (complex_mul:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex)) =
             (complex_mul:complex->complex->complex)
             ((complex_add:complex->complex->complex) (a:complex)
             (x:complex))
             ((poly:(complex)list->complex->complex) (q':(complex)list)
             (x:complex))) =
    ((?(q:(complex)list).
          !(x:complex).
              (poly:(complex)list->complex->complex) (p:(complex)list)
              (x:complex) =
              (complex_mul:complex->complex->complex)
              ((complex_add:complex->complex->complex) (a:complex)
              (x:complex))
              ((poly:(complex)list->complex->complex) (q:(complex)list)
              (x:complex))) \/
     (?(q':(complex)list).
          !(x:complex).
              (poly:(complex)list->complex->complex) (q:(complex)list)
              (x:complex) =
              (complex_mul:complex->complex->complex)
              ((complex_add:complex->complex->complex) (a:complex)
              (x:complex))
              ((poly:(complex)list->complex->complex)
               (q':(complex)list)
              (x:complex)))) [23]
      by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),11,22;
    (?(q':(complex)list).
         !(x:complex).
             (complex_mul:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex)) =
             (complex_mul:complex->complex->complex)
             ((complex_add:complex->complex->complex) (a:complex)
             ((complex_mul:complex->complex->complex) (x:complex)
             ((complex_add:complex->complex->complex)
              ((Cx:real->complex) ((real_of_num:num->real)1))
             ((complex_mul:complex->complex->complex) (x:complex)
             ((Cx:real->complex) ((real_of_num:num->real)0))))))
             ((poly:(complex)list->complex->complex) (q':(complex)list)
             (x:complex))) =
    ((?(q:(complex)list).
          !(x:complex).
              (poly:(complex)list->complex->complex) (p:(complex)list)
              (x:complex) =
              (complex_mul:complex->complex->complex)
              ((complex_add:complex->complex->complex) (a:complex)
              ((complex_mul:complex->complex->complex) (x:complex)
              ((complex_add:complex->complex->complex)
               ((Cx:real->complex) ((real_of_num:num->real)1))
              ((complex_mul:complex->complex->complex) (x:complex)
              ((Cx:real->complex) ((real_of_num:num->real)0))))))
              ((poly:(complex)list->complex->complex) (q:(complex)list)
              (x:complex))) \/
     (?(q':(complex)list).
          !(x:complex).
              (poly:(complex)list->complex->complex) (q:(complex)list)
              (x:complex) =
              (complex_mul:complex->complex->complex)
              ((complex_add:complex->complex->complex) (a:complex)
              ((complex_mul:complex->complex->complex) (x:complex)
              ((complex_add:complex->complex->complex)
               ((Cx:real->complex) ((real_of_num:num->real)1))
              ((complex_mul:complex->complex->complex) (x:complex)
              ((Cx:real->complex) ((real_of_num:num->real)0))))))
              ((poly:(complex)list->complex->complex)
               (q':(complex)list)
              (x:complex)))) [24]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; COMPLEX_MUL_RID]),23;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides; POLY_MUL; FUN_EQ_THM; poly]),24;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let POLY_DIVIDES_REFL = Miz3_inline.prove
 (`!p. p divides p`,
  ("@binding:Complex/cpoly.ml:407:4:POLY_DIVIDES_REFL:0", {miz|!(p:(complex)list).
    (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    (p:(complex)list) [1]
proof
  let p be (complex)list;
  !(x:complex).
      (poly:(complex)list->complex->complex) (p:(complex)list)
      (x:complex) =
      (complex_mul:complex->complex->complex)
      ((poly:(complex)list->complex->complex) (p:(complex)list)
      (x:complex))
      ((complex_add:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)1))
      ((complex_mul:complex->complex->complex) (x:complex)
      ((Cx:real->complex) ((real_of_num:num->real)0)))) [2]
    by SIMPLE_COMPLEX_ARITH_TAC;
  (poly:(complex)list->complex->complex) (p:(complex)list) =
  (poly:(complex)list->complex->complex)
  ((poly_mul:(complex)list->(complex)list->(complex)list)
   (p:(complex)list)
  [(Cx:real->complex) ((real_of_num:num->real)1)]) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; poly]),2;
  ?(q:(complex)list).
      (poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       (p:(complex)list)
      (q:(complex)list)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "[Cx(&1)]")),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides]),4;
|miz}));;

let POLY_DIVIDES_TRANS = Miz3_inline.prove
 (`!p q r. p divides q /\ q divides r ==> p divides r`,
  ("@binding:Complex/cpoly.ml:412:4:POLY_DIVIDES_TRANS:0", {miz|!(p:(complex)list) (q:(complex)list) (r:(complex)list).
    (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    (q:(complex)list) /\
    (poly_divides:(complex)list->(complex)list->bool) (q:(complex)list)
    (r:(complex)list)
    ==> (poly_divides:(complex)list->(complex)list->bool)
        (p:(complex)list)
        (r:(complex)list) [1]
proof
  !(q:(complex)list) (p:(complex)list) (r:(complex)list).
      (poly_divides:(complex)list->(complex)list->bool)
      (p:(complex)list)
      (q:(complex)list) /\
      (poly_divides:(complex)list->(complex)list->bool)
      (q:(complex)list)
      (r:(complex)list)
      ==> (poly_divides:(complex)list->(complex)list->bool)
          (p:(complex)list)
          (r:(complex)list) [2]
  proof
    let q p r be (complex)list;
    !(s:(complex)list).
        (poly:(complex)list->complex->complex) (r:(complex)list) =
        (poly:(complex)list->complex->complex)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (q:(complex)list)
        (s:(complex)list))
        ==> (?(q':(complex)list).
                 (poly:(complex)list->complex->complex)
                 (q:(complex)list) =
                 (poly:(complex)list->complex->complex)
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  (p:(complex)list)
                 (q':(complex)list)))
        ==> (?(q:(complex)list).
                 (poly:(complex)list->complex->complex)
                 (r:(complex)list) =
                 (poly:(complex)list->complex->complex)
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  (p:(complex)list)
                 (q:(complex)list))) [3]
    proof
      let s be (complex)list;
      assume (poly:(complex)list->complex->complex) (r:(complex)list) =
             (poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              (q:(complex)list)
             (s:(complex)list)) [4];
      !(t:(complex)list).
          (poly:(complex)list->complex->complex) (q:(complex)list) =
          (poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
          (t:(complex)list))
          ==> (?(q:(complex)list).
                   (poly:(complex)list->complex->complex)
                   (r:(complex)list) =
                   (poly:(complex)list->complex->complex)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (p:(complex)list)
                   (q:(complex)list))) [5]
      proof
        let t be (complex)list;
        assume (poly:(complex)list->complex->complex) (q:(complex)list) =
               (poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
               (p:(complex)list)
               (t:(complex)list)) [6];
        (poly:(complex)list->complex->complex) (r:(complex)list) =
        (poly:(complex)list->complex->complex)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (p:(complex)list)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (t:(complex)list)
        (s:(complex)list))) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [FUN_EQ_THM; POLY_MUL; COMPLEX_MUL_ASSOC]),4,6;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "(poly_mul:(complex)list->(complex)list->(complex)list) (t:(complex)list)\n(s:(complex)list)")),4,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:complex list") ASSUME_TAC)),4,5;
    (?(q':(complex)list).
         (poly:(complex)list->complex->complex) (r:(complex)list) =
         (poly:(complex)list->complex->complex)
         ((poly_mul:(complex)list->(complex)list->(complex)list)
          (q:(complex)list)
         (q':(complex)list)))
    ==> (?(q':(complex)list).
             (poly:(complex)list->complex->complex) (q:(complex)list) =
             (poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              (p:(complex)list)
             (q':(complex)list)))
    ==> (?(q:(complex)list).
             (poly:(complex)list->complex->complex) (r:(complex)list) =
             (poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              (p:(complex)list)
             (q:(complex)list))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:complex list") ASSUME_TAC)),3;
    (?(q':(complex)list).
         (poly:(complex)list->complex->complex) (q:(complex)list) =
         (poly:(complex)list->complex->complex)
         ((poly_mul:(complex)list->(complex)list->(complex)list)
          (p:(complex)list)
         (q':(complex)list))) /\
    (?(q':(complex)list).
         (poly:(complex)list->complex->complex) (r:(complex)list) =
         (poly:(complex)list->complex->complex)
         ((poly_mul:(complex)list->(complex)list->(complex)list)
          (q:(complex)list)
         (q':(complex)list)))
    ==> (?(q:(complex)list).
             (poly:(complex)list->complex->complex) (r:(complex)list) =
             (poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              (p:(complex)list)
             (q:(complex)list))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN MP_TAC)),8;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides]),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let POLY_DIVIDES_EXP = Miz3_inline.prove
 (`!p m n. m <= n ==> (p exp m) divides (p exp n)`,
  ("@binding:Complex/cpoly.ml:421:4:POLY_DIVIDES_EXP:0", {miz|!(p:(complex)list) (m:num) (n:num).
    (m:num) <= (n:num)
    ==> (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
        (m:num))
        ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
        (n:num)) [1]
proof
  !(m:num) (n:num) (p:(complex)list).
      (m:num) <= (n:num)
      ==> (poly_divides:(complex)list->(complex)list->bool)
          ((poly_exp:(complex)list->num->(complex)list)
           (p:(complex)list)
          (m:num))
          ((poly_exp:(complex)list->num->(complex)list)
           (p:(complex)list)
          (n:num)) [2]
  proof
    let m n be num;
    let p be (complex)list;
    !(d:num).
        (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
        (m:num))
        ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
        ((m:num) + (d:num))) [3]
    proof
      let d be num;
      (poly_divides:(complex)list->(complex)list->bool)
      ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
      (m:num))
      ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
      ((m:num) + 0)) [4] by REWRITE_TAC [ADD_CLAUSES; POLY_DIVIDES_REFL];
      !(d:num).
          (poly_divides:(complex)list->(complex)list->bool)
          ((poly_exp:(complex)list->num->(complex)list)
           (p:(complex)list)
          (m:num))
          ((poly_exp:(complex)list->num->(complex)list)
           (p:(complex)list)
          ((m:num) + (d:num)))
          ==> (poly_divides:(complex)list->(complex)list->bool)
              ((poly_exp:(complex)list->num->(complex)list)
               (p:(complex)list)
              (m:num))
              ((poly_exp:(complex)list->num->(complex)list)
               (p:(complex)list)
              ((m:num) + (SUC:num->num) (d:num))) [5]
      proof
        let d be num;
        assume (poly_divides:(complex)list->(complex)list->bool)
               ((poly_exp:(complex)list->num->(complex)list)
                (p:(complex)list)
               (m:num))
               ((poly_exp:(complex)list->num->(complex)list)
                (p:(complex)list)
               ((m:num) + (d:num))) [6];
        !(x:complex).
            (complex_mul:complex->complex->complex)
            ((poly:(complex)list->complex->complex) (p:(complex)list)
            (x:complex))
            ((poly:(complex)list->complex->complex)
             ((poly_exp:(complex)list->num->(complex)list)
              (p:(complex)list)
             ((m:num) + (d:num)))
            (x:complex)) =
            (complex_mul:complex->complex->complex)
            ((poly:(complex)list->complex->complex)
             ((poly_exp:(complex)list->num->(complex)list)
              (p:(complex)list)
             ((m:num) + (d:num)))
            (x:complex))
            ((poly:(complex)list->complex->complex) (p:(complex)list)
            (x:complex)) [7]
          by MIZ3_HOL_CONTEXT [""] (SIMPLE_COMPLEX_ARITH_TAC),6;
        (poly:(complex)list->complex->complex)
        ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
        ((SUC:num->num) ((m:num) + (d:num)))) =
        (poly:(complex)list->complex->complex)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         ((poly_exp:(complex)list->num->(complex)list)
          (p:(complex)list)
         ((m:num) + (d:num)))
        (p:(complex)list)) [8]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly_exp; FUN_EQ_THM; POLY_MUL]),6,7;
        ?(q:(complex)list).
            (poly:(complex)list->complex->complex)
            ((poly_exp:(complex)list->num->(complex)list)
             (p:(complex)list)
            ((SUC:num->num) ((m:num) + (d:num)))) =
            (poly:(complex)list->complex->complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             ((poly_exp:(complex)list->num->(complex)list)
              (p:(complex)list)
             ((m:num) + (d:num)))
            (q:(complex)list)) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "p:complex list")),6,8;
        (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
        ((m:num) + (d:num)))
        ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
        ((SUC:num->num) ((m:num) + (d:num)))) [10]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [divides]),6,9;
        (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
        (m:num))
        ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
        ((m:num) + (d:num))) /\
        (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
        ((m:num) + (d:num)))
        ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
        ((SUC:num->num) ((m:num) + (d:num)))) [11]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,10;
        ?(q:(complex)list).
            (poly_divides:(complex)list->(complex)list->bool)
            ((poly_exp:(complex)list->num->(complex)list)
             (p:(complex)list)
            (m:num))
            (q:(complex)list) /\
            (poly_divides:(complex)list->(complex)list->bool)
            (q:(complex)list)
            ((poly_exp:(complex)list->num->(complex)list)
             (p:(complex)list)
            ((SUC:num->num) ((m:num) + (d:num)))) [12]
          by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "(poly_exp:(complex)list->num->(complex)list) (p:(complex)list)\n((m:num) + (d:num))")),6,11;
        (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
        (m:num))
        ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
        ((SUC:num->num) ((m:num) + (d:num)))) [13]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC POLY_DIVIDES_TRANS),6,12;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES; POLY_DIVIDES_REFL]),6,13;
      !(d:num).
          (poly_divides:(complex)list->(complex)list->bool)
          ((poly_exp:(complex)list->num->(complex)list)
           (p:(complex)list)
          (m:num))
          ((poly_exp:(complex)list->num->(complex)list)
           (p:(complex)list)
          ((m:num) + (d:num))) [14]
        by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "d:num"), (parse_term "d:num"))),14;
    (?(d:num). (n:num) = (m:num) + (d:num))
    ==> (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
        (m:num))
        ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
        (n:num)) [15]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_EXISTS]),15;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let POLY_EXP_DIVIDES = Miz3_inline.prove
 (`!p q m n. (p exp n) divides q /\ m <= n ==> (p exp m) divides q`,
  ("@binding:Complex/cpoly.ml:433:4:POLY_EXP_DIVIDES:0", {miz|!(p:(complex)list) (q:(complex)list) (m:num) (n:num).
    (poly_divides:(complex)list->(complex)list->bool)
    ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
    (n:num))
    (q:(complex)list) /\
    (m:num) <= (n:num)
    ==> (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list) (p:(complex)list)
        (m:num))
        (q:(complex)list) [1] by MESON_TAC [POLY_DIVIDES_TRANS; POLY_DIVIDES_EXP];
|miz}));;

let POLY_DIVIDES_ADD = Miz3_inline.prove
 (`!p q r. p divides q /\ p divides r ==> p divides (q ++ r)`,
  ("@binding:Complex/cpoly.ml:437:4:POLY_DIVIDES_ADD:0", {miz|!(p:(complex)list) (q:(complex)list) (r:(complex)list).
    (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    (q:(complex)list) /\
    (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    (r:(complex)list)
    ==> (poly_divides:(complex)list->(complex)list->bool)
        (p:(complex)list)
        ((poly_add:(complex)list->(complex)list->(complex)list)
         (q:(complex)list)
        (r:(complex)list)) [1]
proof
  let p q r be (complex)list;
  !(s:(complex)list).
      (poly:(complex)list->complex->complex) (r:(complex)list) =
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       (p:(complex)list)
      (s:(complex)list))
      ==> (?(q':(complex)list).
               (poly:(complex)list->complex->complex) (q:(complex)list) =
               (poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                (p:(complex)list)
               (q':(complex)list)))
      ==> (?(q':(complex)list).
               (poly:(complex)list->complex->complex)
               ((poly_add:(complex)list->(complex)list->(complex)list)
                (q:(complex)list)
               (r:(complex)list)) =
               (poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                (p:(complex)list)
               (q':(complex)list))) [2]
  proof
    let s be (complex)list;
    assume (poly:(complex)list->complex->complex) (r:(complex)list) =
           (poly:(complex)list->complex->complex)
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            (p:(complex)list)
           (s:(complex)list)) [3];
    !(t:(complex)list).
        (poly:(complex)list->complex->complex) (q:(complex)list) =
        (poly:(complex)list->complex->complex)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (p:(complex)list)
        (t:(complex)list))
        ==> (?(q':(complex)list).
                 (poly:(complex)list->complex->complex)
                 ((poly_add:(complex)list->(complex)list->(complex)list)
                  (q:(complex)list)
                 (r:(complex)list)) =
                 (poly:(complex)list->complex->complex)
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  (p:(complex)list)
                 (q':(complex)list))) [4]
    proof
      let t be (complex)list;
      assume (poly:(complex)list->complex->complex) (q:(complex)list) =
             (poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              (p:(complex)list)
             (t:(complex)list)) [5];
      !(x:complex).
          (complex_add:complex->complex->complex)
          ((complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex))
          ((poly:(complex)list->complex->complex) (t:(complex)list)
          (x:complex)))
          ((complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex))
          ((poly:(complex)list->complex->complex) (s:(complex)list)
          (x:complex))) =
          (complex_mul:complex->complex->complex)
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (x:complex))
          ((complex_add:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (t:(complex)list)
           (x:complex))
          ((poly:(complex)list->complex->complex) (s:(complex)list)
          (x:complex))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (SIMPLE_COMPLEX_ARITH_TAC),3,5;
      (poly:(complex)list->complex->complex)
      ((poly_add:(complex)list->(complex)list->(complex)list)
       (q:(complex)list)
      (r:(complex)list)) =
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       (p:(complex)list)
      ((poly_add:(complex)list->(complex)list->(complex)list)
       (t:(complex)list)
      (s:(complex)list))) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [FUN_EQ_THM; POLY_ADD; POLY_MUL]),3,5,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "(poly_add:(complex)list->(complex)list->(complex)list) (t:(complex)list)\n(s:(complex)list)")),3,5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:complex list") ASSUME_TAC)),3,4;
  (?(q:(complex)list).
       (poly:(complex)list->complex->complex) (r:(complex)list) =
       (poly:(complex)list->complex->complex)
       ((poly_mul:(complex)list->(complex)list->(complex)list)
        (p:(complex)list)
       (q:(complex)list)))
  ==> (?(q':(complex)list).
           (poly:(complex)list->complex->complex) (q:(complex)list) =
           (poly:(complex)list->complex->complex)
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            (p:(complex)list)
           (q':(complex)list)))
  ==> (?(q':(complex)list).
           (poly:(complex)list->complex->complex)
           ((poly_add:(complex)list->(complex)list->(complex)list)
            (q:(complex)list)
           (r:(complex)list)) =
           (poly:(complex)list->complex->complex)
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            (p:(complex)list)
           (q':(complex)list))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:complex list") ASSUME_TAC)),2;
  (?(q':(complex)list).
       (poly:(complex)list->complex->complex) (q:(complex)list) =
       (poly:(complex)list->complex->complex)
       ((poly_mul:(complex)list->(complex)list->(complex)list)
        (p:(complex)list)
       (q':(complex)list))) /\
  (?(q:(complex)list).
       (poly:(complex)list->complex->complex) (r:(complex)list) =
       (poly:(complex)list->complex->complex)
       ((poly_mul:(complex)list->(complex)list->(complex)list)
        (p:(complex)list)
       (q:(complex)list)))
  ==> (?(q':(complex)list).
           (poly:(complex)list->complex->complex)
           ((poly_add:(complex)list->(complex)list->(complex)list)
            (q:(complex)list)
           (r:(complex)list)) =
           (poly:(complex)list->complex->complex)
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            (p:(complex)list)
           (q':(complex)list))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN MP_TAC)),8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides]),9;
|miz}));;

let POLY_DIVIDES_SUB = Miz3_inline.prove
 (`!p q r. p divides q /\ p divides (q ++ r) ==> p divides r`,
  ("@binding:Complex/cpoly.ml:447:4:POLY_DIVIDES_SUB:0", {miz|!(p:(complex)list) (q:(complex)list) (r:(complex)list).
    (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    (q:(complex)list) /\
    (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    ((poly_add:(complex)list->(complex)list->(complex)list)
     (q:(complex)list)
    (r:(complex)list))
    ==> (poly_divides:(complex)list->(complex)list->bool)
        (p:(complex)list)
        (r:(complex)list) [1]
proof
  !(q:(complex)list) (p:(complex)list) (r:(complex)list).
      (poly_divides:(complex)list->(complex)list->bool)
      (p:(complex)list)
      (q:(complex)list) /\
      (poly_divides:(complex)list->(complex)list->bool)
      (p:(complex)list)
      ((poly_add:(complex)list->(complex)list->(complex)list)
       (q:(complex)list)
      (r:(complex)list))
      ==> (poly_divides:(complex)list->(complex)list->bool)
          (p:(complex)list)
          (r:(complex)list) [2]
  proof
    let q p r be (complex)list;
    !(s:(complex)list).
        (poly:(complex)list->complex->complex)
        ((poly_add:(complex)list->(complex)list->(complex)list)
         (q:(complex)list)
        (r:(complex)list)) =
        (poly:(complex)list->complex->complex)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (p:(complex)list)
        (s:(complex)list))
        ==> (?(q':(complex)list).
                 (poly:(complex)list->complex->complex)
                 (q:(complex)list) =
                 (poly:(complex)list->complex->complex)
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  (p:(complex)list)
                 (q':(complex)list)))
        ==> (?(q:(complex)list).
                 (poly:(complex)list->complex->complex)
                 (r:(complex)list) =
                 (poly:(complex)list->complex->complex)
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  (p:(complex)list)
                 (q:(complex)list))) [3]
    proof
      let s be (complex)list;
      assume (poly:(complex)list->complex->complex)
             ((poly_add:(complex)list->(complex)list->(complex)list)
              (q:(complex)list)
             (r:(complex)list)) =
             (poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              (p:(complex)list)
             (s:(complex)list)) [4];
      !(t:(complex)list).
          (poly:(complex)list->complex->complex) (q:(complex)list) =
          (poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
          (t:(complex)list))
          ==> (?(q:(complex)list).
                   (poly:(complex)list->complex->complex)
                   (r:(complex)list) =
                   (poly:(complex)list->complex->complex)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (p:(complex)list)
                   (q:(complex)list))) [5]
      proof
        let t be (complex)list;
        assume (poly:(complex)list->complex->complex) (q:(complex)list) =
               (poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
               (p:(complex)list)
               (t:(complex)list)) [6];
        (!(x:complex).
             (complex_mul:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (s:(complex)list)
             (x:complex)) =
             (complex_add:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (r:(complex)list)
             (x:complex)))
        ==> (!(x:complex).
                 (complex_mul:complex->complex->complex)
                 ((poly:(complex)list->complex->complex)
                  (p:(complex)list)
                 (x:complex))
                 ((poly:(complex)list->complex->complex)
                  (t:(complex)list)
                 (x:complex)) =
                 (poly:(complex)list->complex->complex)
                 (q:(complex)list)
                 (x:complex))
        ==> (!(x:complex).
                 (poly:(complex)list->complex->complex)
                 (r:(complex)list)
                 (x:complex) =
                 (complex_mul:complex->complex->complex)
                 ((poly:(complex)list->complex->complex)
                  (p:(complex)list)
                 (x:complex))
                 ((complex_add:complex->complex->complex)
                  ((poly:(complex)list->complex->complex)
                   (s:(complex)list)
                  (x:complex))
                 ((complex_neg:complex->complex)
                 ((poly:(complex)list->complex->complex)
                  (t:(complex)list)
                 (x:complex))))) [7]
        proof
          assume !(x:complex).
                     (complex_mul:complex->complex->complex)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (s:(complex)list)
                     (x:complex)) =
                     (complex_add:complex->complex->complex)
                     ((poly:(complex)list->complex->complex)
                      (q:(complex)list)
                     (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (r:(complex)list)
                     (x:complex)) [8];
          assume !(x:complex).
                     (complex_mul:complex->complex->complex)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (t:(complex)list)
                     (x:complex)) =
                     (poly:(complex)list->complex->complex)
                     (q:(complex)list)
                     (x:complex) [9];
          !(x:complex).
              (poly:(complex)list->complex->complex) (r:(complex)list)
              (x:complex) =
              (complex_add:complex->complex->complex)
              ((complex_add:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                (q:(complex)list)
               (x:complex))
              ((poly:(complex)list->complex->complex) (r:(complex)list)
              (x:complex)))
              ((complex_neg:complex->complex)
              ((poly:(complex)list->complex->complex) (q:(complex)list)
              (x:complex))) [10]
            by MIZ3_HOL_CONTEXT [""; ""] (SIMPLE_COMPLEX_ARITH_TAC),9,8;
          !(x:complex).
              (poly:(complex)list->complex->complex) (r:(complex)list)
              (x:complex) =
              (complex_add:complex->complex->complex)
              ((complex_mul:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (x:complex))
              ((poly:(complex)list->complex->complex) (s:(complex)list)
              (x:complex)))
              ((complex_neg:complex->complex)
              ((complex_mul:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (x:complex))
              ((poly:(complex)list->complex->complex) (t:(complex)list)
              (x:complex)))) [11]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),9,8,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [COMPLEX_ADD_LDISTRIB; COMPLEX_MUL_RNEG]),9,8,11;
        (!(x:complex).
             (poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex) =
             (complex_mul:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (t:(complex)list)
             (x:complex))) /\
        (!(x:complex).
             (complex_add:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (r:(complex)list)
             (x:complex)) =
             (complex_mul:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (s:(complex)list)
             (x:complex)))
        ==> (!(x:complex).
                 (poly:(complex)list->complex->complex)
                 (r:(complex)list)
                 (x:complex) =
                 (complex_mul:complex->complex->complex)
                 ((poly:(complex)list->complex->complex)
                  (p:(complex)list)
                 (x:complex))
                 ((complex_add:complex->complex->complex)
                  ((poly:(complex)list->complex->complex)
                   (s:(complex)list)
                  (x:complex))
                 ((complex_neg:complex->complex)
                 ((poly:(complex)list->complex->complex)
                  (t:(complex)list)
                 (x:complex))))) [12]
          by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)),7;
        (poly:(complex)list->complex->complex) (q:(complex)list) =
        (poly:(complex)list->complex->complex)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (p:(complex)list)
        (t:(complex)list)) /\
        (poly:(complex)list->complex->complex)
        ((poly_add:(complex)list->(complex)list->(complex)list)
         (q:(complex)list)
        (r:(complex)list)) =
        (poly:(complex)list->complex->complex)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (p:(complex)list)
        (s:(complex)list))
        ==> (poly:(complex)list->complex->complex) (r:(complex)list) =
            (poly:(complex)list->complex->complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             (p:(complex)list)
            ((poly_add:(complex)list->(complex)list->(complex)list)
             (s:(complex)list)
            ((poly_neg:(complex)list->(complex)list) (t:(complex)list)))) [13]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_ADD; POLY_MUL; POLY_NEG]),12;
        (poly:(complex)list->complex->complex) (r:(complex)list) =
        (poly:(complex)list->complex->complex)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (p:(complex)list)
        ((poly_add:(complex)list->(complex)list->(complex)list)
         (s:(complex)list)
        ((poly_neg:(complex)list->(complex)list) (t:(complex)list)))) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),4,6,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "(poly_add:(complex)list->(complex)list->(complex)list) (s:(complex)list)\n((poly_neg:(complex)list->(complex)list) (t:(complex)list))")),4,6,14;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:complex list") ASSUME_TAC)),4,5;
    (?(q':(complex)list).
         (poly:(complex)list->complex->complex)
         ((poly_add:(complex)list->(complex)list->(complex)list)
          (q:(complex)list)
         (r:(complex)list)) =
         (poly:(complex)list->complex->complex)
         ((poly_mul:(complex)list->(complex)list->(complex)list)
          (p:(complex)list)
         (q':(complex)list)))
    ==> (?(q':(complex)list).
             (poly:(complex)list->complex->complex) (q:(complex)list) =
             (poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              (p:(complex)list)
             (q':(complex)list)))
    ==> (?(q:(complex)list).
             (poly:(complex)list->complex->complex) (r:(complex)list) =
             (poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              (p:(complex)list)
             (q:(complex)list))) [15]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:complex list") ASSUME_TAC)),3;
    (?(q':(complex)list).
         (poly:(complex)list->complex->complex) (q:(complex)list) =
         (poly:(complex)list->complex->complex)
         ((poly_mul:(complex)list->(complex)list->(complex)list)
          (p:(complex)list)
         (q':(complex)list))) /\
    (?(q':(complex)list).
         (poly:(complex)list->complex->complex)
         ((poly_add:(complex)list->(complex)list->(complex)list)
          (q:(complex)list)
         (r:(complex)list)) =
         (poly:(complex)list->complex->complex)
         ((poly_mul:(complex)list->(complex)list->(complex)list)
          (p:(complex)list)
         (q':(complex)list)))
    ==> (?(q:(complex)list).
             (poly:(complex)list->complex->complex) (r:(complex)list) =
             (poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              (p:(complex)list)
             (q:(complex)list))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN MP_TAC)),15;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides]),16;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let POLY_DIVIDES_SUB2 = Miz3_inline.prove
 (`!p q r. p divides r /\ p divides (q ++ r) ==> p divides q`,
  ("@binding:Complex/cpoly.ml:460:4:POLY_DIVIDES_SUB2:0", {miz|!(p:(complex)list) (q:(complex)list) (r:(complex)list).
    (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    (r:(complex)list) /\
    (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    ((poly_add:(complex)list->(complex)list->(complex)list)
     (q:(complex)list)
    (r:(complex)list))
    ==> (poly_divides:(complex)list->(complex)list->bool)
        (p:(complex)list)
        (q:(complex)list) [1]
proof
  !(r:(complex)list) (p:(complex)list) (q:(complex)list).
      (poly_divides:(complex)list->(complex)list->bool)
      (p:(complex)list)
      ((poly_add:(complex)list->(complex)list->(complex)list)
       (q:(complex)list)
      (r:(complex)list))
      ==> (poly_divides:(complex)list->(complex)list->bool)
          (p:(complex)list)
          (r:(complex)list)
      ==> (poly_divides:(complex)list->(complex)list->bool)
          (p:(complex)list)
          (q:(complex)list) [2]
  proof
    let r p q be (complex)list;
    assume (poly_divides:(complex)list->(complex)list->bool)
           (p:(complex)list)
           ((poly_add:(complex)list->(complex)list->(complex)list)
            (q:(complex)list)
           (r:(complex)list)) [3];
    assume (poly_divides:(complex)list->(complex)list->bool)
           (p:(complex)list)
           (r:(complex)list) [4];
    !(s:(complex)list).
        (!(x:complex).
             (complex_add:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (r:(complex)list)
             (x:complex)) =
             (complex_mul:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (s:(complex)list)
             (x:complex)))
        ==> (?(q':(complex)list).
                 !(x:complex).
                     (complex_add:complex->complex->complex)
                     ((poly:(complex)list->complex->complex)
                      (r:(complex)list)
                     (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (q:(complex)list)
                     (x:complex)) =
                     (complex_mul:complex->complex->complex)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (q':(complex)list)
                     (x:complex))) [5]
    proof
      let s be (complex)list;
      assume !(x:complex).
               (complex_add:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                (q:(complex)list)
               (x:complex))
               ((poly:(complex)list->complex->complex)
                (r:(complex)list)
               (x:complex)) =
               (complex_mul:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (x:complex))
               ((poly:(complex)list->complex->complex)
                (s:(complex)list)
               (x:complex)) [6];
      !(x:complex).
          (complex_add:complex->complex->complex)
          ((poly:(complex)list->complex->complex) (r:(complex)list)
          (x:complex))
          ((poly:(complex)list->complex->complex) (q:(complex)list)
          (x:complex)) =
          (complex_mul:complex->complex->complex)
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (x:complex))
          ((poly:(complex)list->complex->complex) (s:(complex)list)
          (x:complex)) [7]
      proof
        let x be complex;
        (complex_add:complex->complex->complex)
        ((poly:(complex)list->complex->complex) (q:(complex)list)
        (x:complex))
        ((poly:(complex)list->complex->complex) (r:(complex)list)
        (x:complex)) =
        (complex_mul:complex->complex->complex)
        ((poly:(complex)list->complex->complex) (p:(complex)list)
        (x:complex))
        ((poly:(complex)list->complex->complex) (s:(complex)list)
        (x:complex))
        ==> (complex_add:complex->complex->complex)
            ((poly:(complex)list->complex->complex) (r:(complex)list)
            (x:complex))
            ((poly:(complex)list->complex->complex) (q:(complex)list)
            (x:complex)) =
            (complex_mul:complex->complex->complex)
            ((poly:(complex)list->complex->complex) (p:(complex)list)
            (x:complex))
            ((poly:(complex)list->complex->complex) (s:(complex)list)
            (x:complex)) [8]
          by MIZ3_HOL_CONTEXT [""] (SIMPLE_COMPLEX_ARITH_TAC),4;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM ((o) MP_TAC (SPEC (parse_term "x:complex")))),4,6,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "s:complex list")),4,6,7;
    (?(q':(complex)list).
         !(x:complex).
             (complex_add:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (r:(complex)list)
             (x:complex)) =
             (complex_mul:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (q':(complex)list)
             (x:complex)))
    ==> (?(q':(complex)list).
             !(x:complex).
                 (complex_add:complex->complex->complex)
                 ((poly:(complex)list->complex->complex)
                  (r:(complex)list)
                 (x:complex))
                 ((poly:(complex)list->complex->complex)
                  (q:(complex)list)
                 (x:complex)) =
                 (complex_mul:complex->complex->complex)
                 ((poly:(complex)list->complex->complex)
                  (p:(complex)list)
                 (x:complex))
                 ((poly:(complex)list->complex->complex)
                  (q':(complex)list)
                 (x:complex))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "s:complex list"))),4,5;
    (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    ((poly_add:(complex)list->(complex)list->(complex)list)
     (q:(complex)list)
    (r:(complex)list))
    ==> (poly_divides:(complex)list->(complex)list->bool)
        (p:(complex)list)
        ((poly_add:(complex)list->(complex)list->(complex)list)
         (r:(complex)list)
        (q:(complex)list)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [divides; POLY_ADD; FUN_EQ_THM; POLY_MUL]),4,9;
    (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    ((poly_add:(complex)list->(complex)list->(complex)list)
     (r:(complex)list)
    (q:(complex)list)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)\n((poly_add:(complex)list->(complex)list->(complex)list) (q:(complex)list)\n(r:(complex)list))")),4,3,10;
    (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    (r:(complex)list) /\
    (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    ((poly_add:(complex)list->(complex)list->(complex)list)
     (r:(complex)list)
    (q:(complex)list)) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,11;
    ?(q':(complex)list).
        (poly_divides:(complex)list->(complex)list->bool)
        (p:(complex)list)
        (q':(complex)list) /\
        (poly_divides:(complex)list->(complex)list->bool)
        (p:(complex)list)
        ((poly_add:(complex)list->(complex)list->(complex)list)
         (q':(complex)list)
        (q:(complex)list)) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "r:complex list")),4,3,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC POLY_DIVIDES_SUB),4,3,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let POLY_DIVIDES_ZERO = Miz3_inline.prove
 (`!p q. (poly p = poly []) ==> q divides p`,
  ("@binding:Complex/cpoly.ml:471:4:POLY_DIVIDES_ZERO:0", {miz|!(p:(complex)list) (q:(complex)list).
    (poly:(complex)list->complex->complex) (p:(complex)list) =
    (poly:(complex)list->complex->complex) []
    ==> (poly_divides:(complex)list->(complex)list->bool)
        (q:(complex)list)
        (p:(complex)list) [1]
proof
  !(q:(complex)list) (p:(complex)list).
      (poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) []
      ==> (poly_divides:(complex)list->(complex)list->bool)
          (q:(complex)list)
          (p:(complex)list) [2]
  proof
    let q p be (complex)list;
    (poly:(complex)list->complex->complex) (p:(complex)list) =
    (poly:(complex)list->complex->complex) []
    ==> (poly_divides:(complex)list->(complex)list->bool)
        (q:(complex)list)
        (p:(complex)list) [3]
    proof
      assume (poly:(complex)list->complex->complex) (p:(complex)list) =
             (poly:(complex)list->complex->complex) [] [4];
      (poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       (q:(complex)list)
      []) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [FUN_EQ_THM; POLY_MUL; poly; COMPLEX_MUL_RZERO]),4;
      ?(q':(complex)list).
          (poly:(complex)list->complex->complex) (p:(complex)list) =
          (poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (q:(complex)list)
          (q':(complex)list)) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "[]:complex list")),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [divides]),4,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* At last, we can consider the order of a root.                             *)
(* ------------------------------------------------------------------------- *)

let POLY_ORDER_EXISTS = Miz3_inline.prove
 (`!a d. !p. (LENGTH p = d) /\ ~(poly p = poly [])
             ==> ?n. ([--a; Cx(&1)] exp n) divides p /\
                     ~(([--a; Cx(&1)] exp (SUC n)) divides p)`,
  ("@binding:Complex/cpoly.ml:481:4:POLY_ORDER_EXISTS:0", {miz|!(a:complex) (d:num) (p:(complex)list).
    (LENGTH:(complex)list->num) (p:(complex)list) = (d:num) /\
    ~((poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) [])
    ==> (?(n:num).
             (poly_divides:(complex)list->(complex)list->bool)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (n:num))
             (p:(complex)list) /\
             ~(poly_divides:(complex)list->(complex)list->bool)
              ((poly_exp:(complex)list->num->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              ((SUC:num->num) (n:num)))
              (p:(complex)list)) [1]
proof
  let a be complex;
  !(mulexp:num->(complex)list->(complex)list->(complex)list).
      (!(p:(complex)list) (q:(complex)list) (n:num).
           (mulexp:num->(complex)list->(complex)list->(complex)list)
           ((SUC:num->num) (n:num))
           (p:(complex)list)
           (q:(complex)list) =
           (poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
           ((mulexp:num->(complex)list->(complex)list->(complex)list)
            (n:num)
            (p:(complex)list)
           (q:(complex)list)))
      ==> (!(p:(complex)list) (q:(complex)list).
               (mulexp:num->(complex)list->(complex)list->(complex)list)
               0
               (p:(complex)list)
               (q:(complex)list) =
               (q:(complex)list))
      ==> (!(d:num) (p:(complex)list).
               (LENGTH:(complex)list->num) (p:(complex)list) = (d:num) /\
               ~((poly:(complex)list->complex->complex)
                 (p:(complex)list) =
                 (poly:(complex)list->complex->complex) [])
               ==> (?(n:num).
                        (poly_divides:(complex)list->(complex)list->bool)
                        ((poly_exp:(complex)list->num->(complex)list)
                         [(complex_neg:complex->complex) (a:complex);
                          (Cx:real->complex) ((real_of_num:num->real)1)]
                        (n:num))
                        (p:(complex)list) /\
                        ~(poly_divides:(complex)list->(complex)list->bool)
                         ((poly_exp:(complex)list->num->(complex)list)
                          [(complex_neg:complex->complex) (a:complex);
                           (Cx:real->complex)
                           ((real_of_num:num->real)1)]
                         ((SUC:num->num) (n:num)))
                         (p:(complex)list))) [2]
  proof
    let mulexp be num->(complex)list->(complex)list->(complex)list;
    assume !(p:(complex)list) (q:(complex)list) (n:num).
               (mulexp:num->(complex)list->(complex)list->(complex)list)
               ((SUC:num->num) (n:num))
               (p:(complex)list)
               (q:(complex)list) =
               (poly_mul:(complex)list->(complex)list->(complex)list)
               (p:(complex)list)
               ((mulexp:num->(complex)list->(complex)list->(complex)list)
                (n:num)
                (p:(complex)list)
               (q:(complex)list)) [3];
    assume !(p:(complex)list) (q:(complex)list).
               (mulexp:num->(complex)list->(complex)list->(complex)list)
               0
               (p:(complex)list)
               (q:(complex)list) =
               (q:(complex)list) [4];
    !(p:(complex)list).
        (p:(complex)list) = [] /\
        ~((poly:(complex)list->complex->complex) (p:(complex)list) =
          (poly:(complex)list->complex->complex) [])
        ==> (?(n:num) (q:(complex)list).
                 (p:(complex)list) =
                 (mulexp:num->(complex)list->(complex)list->(complex)list)
                 (n:num)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                 (q:(complex)list) /\
                 ~((poly:(complex)list->complex->complex)
                   (q:(complex)list)
                   (a:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),4,3;
    !(p:(complex)list).
        (LENGTH:(complex)list->num) (p:(complex)list) = 0 /\
        ~((poly:(complex)list->complex->complex) (p:(complex)list) =
          (poly:(complex)list->complex->complex) [])
        ==> (?(n:num) (q:(complex)list).
                 (p:(complex)list) =
                 (mulexp:num->(complex)list->(complex)list->(complex)list)
                 (n:num)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                 (q:(complex)list) /\
                 ~((poly:(complex)list->complex->complex)
                   (q:(complex)list)
                   (a:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0))) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LENGTH_EQ_NIL]),4,3,5;
    !(d:num).
        (!(p:(complex)list).
             (LENGTH:(complex)list->num) (p:(complex)list) = (d:num) /\
             ~((poly:(complex)list->complex->complex) (p:(complex)list) =
               (poly:(complex)list->complex->complex) [])
             ==> (?(n:num) (q:(complex)list).
                      (p:(complex)list) =
                      (mulexp:num->(complex)list->(complex)list->(complex)list)
                      (n:num)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                      (q:(complex)list) /\
                      ~((poly:(complex)list->complex->complex)
                        (q:(complex)list)
                        (a:complex) =
                        (Cx:real->complex) ((real_of_num:num->real)0))))
        ==> (!(p:(complex)list).
                 (LENGTH:(complex)list->num) (p:(complex)list) =
                 (SUC:num->num) (d:num) /\
                 ~((poly:(complex)list->complex->complex)
                   (p:(complex)list) =
                   (poly:(complex)list->complex->complex) [])
                 ==> (?(n:num) (q:(complex)list).
                          (p:(complex)list) =
                          (mulexp:num->(complex)list->(complex)list->(complex)list)
                          (n:num)
                          [(complex_neg:complex->complex) (a:complex);
                           (Cx:real->complex)
                           ((real_of_num:num->real)1)]
                          (q:(complex)list) /\
                          ~((poly:(complex)list->complex->complex)
                            (q:(complex)list)
                            (a:complex) =
                            (Cx:real->complex)
                            ((real_of_num:num->real)0)))) [7]
    proof
      let d be num;
      assume !(p:(complex)list).
                 (LENGTH:(complex)list->num) (p:(complex)list) =
                 (d:num) /\
                 ~((poly:(complex)list->complex->complex)
                   (p:(complex)list) =
                   (poly:(complex)list->complex->complex) [])
                 ==> (?(n:num) (q:(complex)list).
                          (p:(complex)list) =
                          (mulexp:num->(complex)list->(complex)list->(complex)list)
                          (n:num)
                          [(complex_neg:complex->complex) (a:complex);
                           (Cx:real->complex)
                           ((real_of_num:num->real)1)]
                          (q:(complex)list) /\
                          ~((poly:(complex)list->complex->complex)
                            (q:(complex)list)
                            (a:complex) =
                            (Cx:real->complex)
                            ((real_of_num:num->real)0))) [8];
      !(p:(complex)list).
          (LENGTH:(complex)list->num) (p:(complex)list) =
          (SUC:num->num) (d:num) /\
          ~((poly:(complex)list->complex->complex) (p:(complex)list) =
            (poly:(complex)list->complex->complex) [])
          ==> (?(n:num) (q:(complex)list).
                   (p:(complex)list) =
                   (mulexp:num->(complex)list->(complex)list->(complex)list)
                   (n:num)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                   (q:(complex)list) /\
                   ~((poly:(complex)list->complex->complex)
                     (q:(complex)list)
                     (a:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0))) [9]
      proof
        let p be (complex)list;
        (poly:(complex)list->complex->complex) (p:(complex)list)
        (a:complex) =
        (Cx:real->complex) ((real_of_num:num->real)0)
        ==> (LENGTH:(complex)list->num) (p:(complex)list) =
            (SUC:num->num) (d:num) /\
            ~((poly:(complex)list->complex->complex) (p:(complex)list) =
              (poly:(complex)list->complex->complex) [])
        ==> (?(n:num) (q:(complex)list).
                 (p:(complex)list) =
                 (mulexp:num->(complex)list->(complex)list->(complex)list)
                 (n:num)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                 (q:(complex)list) /\
                 ~((poly:(complex)list->complex->complex)
                   (q:(complex)list)
                   (a:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0))) [10]
        proof
          assume (poly:(complex)list->complex->complex)
                 (p:(complex)list)
                 (a:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0) [11];
          ~((poly:(complex)list->complex->complex) (p:(complex)list) =
            (poly:(complex)list->complex->complex) [])
          ==> (LENGTH:(complex)list->num) (p:(complex)list) =
              (SUC:num->num) (d:num)
          ==> (?(n:num) (q:(complex)list).
                   (p:(complex)list) =
                   (mulexp:num->(complex)list->(complex)list->(complex)list)
                   (n:num)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                   (q:(complex)list) /\
                   ~((poly:(complex)list->complex->complex)
                     (q:(complex)list)
                     (a:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0))) [12]
          proof
            assume ~((poly:(complex)list->complex->complex)
                     (p:(complex)list) =
                     (poly:(complex)list->complex->complex) []) [13];
            assume (LENGTH:(complex)list->num) (p:(complex)list) =
                   (SUC:num->num) (d:num) [14];
            (p:(complex)list) = []
            ==> (?(n:num) (q:(complex)list).
                     (p:(complex)list) =
                     (mulexp:num->(complex)list->(complex)list->(complex)list)
                     (n:num)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                     (q:(complex)list) /\
                     ~((poly:(complex)list->complex->complex)
                       (q:(complex)list)
                       (a:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0))) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,8,14,13;
            !(q:(complex)list).
                ~((poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  (q:(complex)list)) =
                  (poly:(complex)list->complex->complex) [])
                ==> (LENGTH:(complex)list->num)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    (q:(complex)list)) =
                    (SUC:num->num) (d:num)
                ==> (?(n:num) (q':(complex)list).
                         (poly_mul:(complex)list->(complex)list->(complex)list)
                         [(complex_neg:complex->complex) (a:complex);
                          (Cx:real->complex) ((real_of_num:num->real)1)]
                         (q:(complex)list) =
                         (mulexp:num->(complex)list->(complex)list->(complex)list)
                         (n:num)
                         [(complex_neg:complex->complex) (a:complex);
                          (Cx:real->complex) ((real_of_num:num->real)1)]
                         (q':(complex)list) /\
                         ~((poly:(complex)list->complex->complex)
                           (q':(complex)list)
                           (a:complex) =
                           (Cx:real->complex)
                           ((real_of_num:num->real)0))) [16]
            proof
              let q be (complex)list;
              assume ~((poly:(complex)list->complex->complex)
                       ((poly_mul:(complex)list->(complex)list->(complex)list)
                        [(complex_neg:complex->complex) (a:complex);
                         (Cx:real->complex) ((real_of_num:num->real)1)]
                       (q:(complex)list)) =
                       (poly:(complex)list->complex->complex) []) [17];
              assume (LENGTH:(complex)list->num)
                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                     (q:(complex)list)) =
                     (SUC:num->num) (d:num) [18];
              ~((poly:(complex)list->complex->complex)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)] =
                (poly:(complex)list->complex->complex) []) /\
              ~((poly:(complex)list->complex->complex)
                (q:(complex)list) =
                (poly:(complex)list->complex->complex) [])
              ==> (LENGTH:(complex)list->num) (q:(complex)list) =
                  (d:num)
              ==> ((LENGTH:(complex)list->num) (q:(complex)list) =
                   (d:num) /\
                   ~((poly:(complex)list->complex->complex)
                     (q:(complex)list) =
                     (poly:(complex)list->complex->complex) [])
                   ==> (?(n:num) (q':(complex)list).
                            (q:(complex)list) =
                            (mulexp:num->(complex)list->(complex)list->(complex)list)
                            (n:num)
                            [(complex_neg:complex->complex) (a:complex);
                             (Cx:real->complex)
                             ((real_of_num:num->real)1)]
                            (q':(complex)list) /\
                            ~((poly:(complex)list->complex->complex)
                              (q':(complex)list)
                              (a:complex) =
                              (Cx:real->complex)
                              ((real_of_num:num->real)0))))
              ==> (?(n:num) (q':(complex)list).
                       (poly_mul:(complex)list->(complex)list->(complex)list)
                       [(complex_neg:complex->complex) (a:complex);
                        (Cx:real->complex) ((real_of_num:num->real)1)]
                       (q:(complex)list) =
                       (mulexp:num->(complex)list->(complex)list->(complex)list)
                       (n:num)
                       [(complex_neg:complex->complex) (a:complex);
                        (Cx:real->complex) ((real_of_num:num->real)1)]
                       (q':(complex)list) /\
                       ~((poly:(complex)list->complex->complex)
                         (q':(complex)list)
                         (a:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0))) [19]
              proof
                assume ~((poly:(complex)list->complex->complex)
                         [(complex_neg:complex->complex) (a:complex);
                          (Cx:real->complex) ((real_of_num:num->real)1)] =
                         (poly:(complex)list->complex->complex) []) /\
                       ~((poly:(complex)list->complex->complex)
                         (q:(complex)list) =
                         (poly:(complex)list->complex->complex) []) [20];
                assume (LENGTH:(complex)list->num) (q:(complex)list) =
                       (d:num) [21];
                !(n:num) (s:(complex)list).
                    ~((poly:(complex)list->complex->complex)
                      (s:(complex)list)
                      (a:complex) =
                      (Cx:real->complex) ((real_of_num:num->real)0))
                    ==> (q:(complex)list) =
                        (mulexp:num->(complex)list->(complex)list->(complex)list)
                        (n:num)
                        [(complex_neg:complex->complex) (a:complex);
                         (Cx:real->complex) ((real_of_num:num->real)1)]
                        (s:(complex)list)
                    ==> (?(n:num) (q':(complex)list).
                             (poly_mul:(complex)list->(complex)list->(complex)list)
                             [(complex_neg:complex->complex)
                              (a:complex);
                              (Cx:real->complex)
                              ((real_of_num:num->real)1)]
                             (q:(complex)list) =
                             (mulexp:num->(complex)list->(complex)list->(complex)list)
                             (n:num)
                             [(complex_neg:complex->complex)
                              (a:complex);
                              (Cx:real->complex)
                              ((real_of_num:num->real)1)]
                             (q':(complex)list) /\
                             ~((poly:(complex)list->complex->complex)
                               (q':(complex)list)
                               (a:complex) =
                               (Cx:real->complex)
                               ((real_of_num:num->real)0))) [22]
                proof
                  let n be num;
                  let s be (complex)list;
                  assume ~((poly:(complex)list->complex->complex)
                           (s:(complex)list)
                           (a:complex) =
                           (Cx:real->complex)
                           ((real_of_num:num->real)0)) [23];
                  assume (q:(complex)list) =
                         (mulexp:num->(complex)list->(complex)list->(complex)list)
                         (n:num)
                         [(complex_neg:complex->complex) (a:complex);
                          (Cx:real->complex) ((real_of_num:num->real)1)]
                         (s:(complex)list) [24];
                  (poly_mul:(complex)list->(complex)list->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                  (q:(complex)list) =
                  (mulexp:num->(complex)list->(complex)list->(complex)list)
                  ((SUC:num->num) (n:num))
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                  (s:(complex)list) /\
                  ~((poly:(complex)list->complex->complex)
                    (s:(complex)list)
                    (a:complex) =
                    (Cx:real->complex) ((real_of_num:num->real)0)) [25]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,21,20,24,23;
                  ?(q':(complex)list).
                      (poly_mul:(complex)list->(complex)list->(complex)list)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                      (q:(complex)list) =
                      (mulexp:num->(complex)list->(complex)list->(complex)list)
                      ((SUC:num->num) (n:num))
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                      (q':(complex)list) /\
                      ~((poly:(complex)list->complex->complex)
                        (q':(complex)list)
                        (a:complex) =
                        (Cx:real->complex) ((real_of_num:num->real)0)) [26]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s:complex list")),4,3,21,20,24,23,25;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "SUC n")),4,3,21,20,24,23,26;
                (?(n:num) (q':(complex)list).
                     (q:(complex)list) =
                     (mulexp:num->(complex)list->(complex)list->(complex)list)
                     (n:num)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                     (q':(complex)list) /\
                     ~((poly:(complex)list->complex->complex)
                       (q':(complex)list)
                       (a:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)))
                ==> (?(n:num) (q':(complex)list).
                         (poly_mul:(complex)list->(complex)list->(complex)list)
                         [(complex_neg:complex->complex) (a:complex);
                          (Cx:real->complex) ((real_of_num:num->real)1)]
                         (q:(complex)list) =
                         (mulexp:num->(complex)list->(complex)list->(complex)list)
                         (n:num)
                         [(complex_neg:complex->complex) (a:complex);
                          (Cx:real->complex) ((real_of_num:num->real)1)]
                         (q':(complex)list) /\
                         ~((poly:(complex)list->complex->complex)
                           (q':(complex)list)
                           (a:complex) =
                           (Cx:real->complex)
                           ((real_of_num:num->real)0))) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "n:num")
     (X_CHOOSE_THEN (parse_term "s:complex list") STRIP_ASSUME_TAC))),4,3,21,20,22;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,21,20,27;
              ((LENGTH:(complex)list->num) (q:(complex)list) = (d:num) /\
               ~((poly:(complex)list->complex->complex)
                 (q:(complex)list) =
                 (poly:(complex)list->complex->complex) [])
               ==> (?(n:num) (q':(complex)list).
                        (q:(complex)list) =
                        (mulexp:num->(complex)list->(complex)list->(complex)list)
                        (n:num)
                        [(complex_neg:complex->complex) (a:complex);
                         (Cx:real->complex) ((real_of_num:num->real)1)]
                        (q':(complex)list) /\
                        ~((poly:(complex)list->complex->complex)
                          (q':(complex)list)
                          (a:complex) =
                          (Cx:real->complex) ((real_of_num:num->real)0))))
              ==> (?(n:num) (q':(complex)list).
                       (poly_mul:(complex)list->(complex)list->(complex)list)
                       [(complex_neg:complex->complex) (a:complex);
                        (Cx:real->complex) ((real_of_num:num->real)1)]
                       (q:(complex)list) =
                       (mulexp:num->(complex)list->(complex)list->(complex)list)
                       (n:num)
                       [(complex_neg:complex->complex) (a:complex);
                        (Cx:real->complex) ((real_of_num:num->real)1)]
                       (q':(complex)list) /\
                       ~((poly:(complex)list->complex->complex)
                         (q':(complex)list)
                         (a:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0))) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC
  (REWRITE_RULE [POLY_LENGTH_MUL; POLY_ENTIRE; DE_MORGAN_THM; SUC_INJ])),4,3,18,17,19;
              (!(p:(complex)list).
                   (LENGTH:(complex)list->num) (p:(complex)list) =
                   (d:num) /\
                   ~((poly:(complex)list->complex->complex)
                     (p:(complex)list) =
                     (poly:(complex)list->complex->complex) [])
                   ==> (?(n:num) (q:(complex)list).
                            (p:(complex)list) =
                            (mulexp:num->(complex)list->(complex)list->(complex)list)
                            (n:num)
                            [(complex_neg:complex->complex) (a:complex);
                             (Cx:real->complex)
                             ((real_of_num:num->real)1)]
                            (q:(complex)list) /\
                            ~((poly:(complex)list->complex->complex)
                              (q:(complex)list)
                              (a:complex) =
                              (Cx:real->complex)
                              ((real_of_num:num->real)0))))
              ==> (?(n:num) (q':(complex)list).
                       (poly_mul:(complex)list->(complex)list->(complex)list)
                       [(complex_neg:complex->complex) (a:complex);
                        (Cx:real->complex) ((real_of_num:num->real)1)]
                       (q:(complex)list) =
                       (mulexp:num->(complex)list->(complex)list->(complex)list)
                       (n:num)
                       [(complex_neg:complex->complex) (a:complex);
                        (Cx:real->complex) ((real_of_num:num->real)1)]
                       (q':(complex)list) /\
                       ~((poly:(complex)list->complex->complex)
                         (q':(complex)list)
                         (a:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0))) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "q:complex list")))),4,3,18,17,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!(p:(complex)list).\n    (LENGTH:(complex)list->num) (p:(complex)list) = (d:num) /\\\n    ~((poly:(complex)list->complex->complex) (p:(complex)list) =\n      (poly:(complex)list->complex->complex) [])\n    ==> (?(n:num) (q:(complex)list).\n             (p:(complex)list) =\n             (mulexp:num->(complex)list->(complex)list->(complex)list)\n             (n:num)\n             [(complex_neg:complex->complex) (a:complex);\n              (Cx:real->complex) ((real_of_num:num->real)1)]\n             (q:(complex)list) /\\\n             ~((poly:(complex)list->complex->complex) (q:(complex)list)\n               (a:complex) =\n               (Cx:real->complex) ((real_of_num:num->real)0)))")),4,3,8,18,17,29;
            (?(q:(complex)list).
                 (p:(complex)list) =
                 (poly_mul:(complex)list->(complex)list->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                 (q:(complex)list))
            ==> (?(n:num) (q:(complex)list).
                     (p:(complex)list) =
                     (mulexp:num->(complex)list->(complex)list->(complex)list)
                     (n:num)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                     (q:(complex)list) /\
                     ~((poly:(complex)list->complex->complex)
                       (q:(complex)list)
                       (a:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0))) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:complex list") SUBST_ALL_TAC)),4,3,8,14,13,16;
            (p:(complex)list) = [] \/
            (?(q:(complex)list).
                 (p:(complex)list) =
                 (poly_mul:(complex)list->(complex)list->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                 (q:(complex)list))
            ==> (?(n:num) (q:(complex)list).
                     (p:(complex)list) =
                     (mulexp:num->(complex)list->(complex)list->(complex)list)
                     (n:num)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                     (q:(complex)list) /\
                     ~((poly:(complex)list->complex->complex)
                       (q:(complex)list)
                       (a:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0))) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),4,3,8,14,13,15,30;
            (poly:(complex)list->complex->complex) (p:(complex)list)
            (a:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)
            ==> (?(n:num) (q:(complex)list).
                     (p:(complex)list) =
                     (mulexp:num->(complex)list->(complex)list->(complex)list)
                     (n:num)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                     (q:(complex)list) /\
                     ~((poly:(complex)list->complex->complex)
                       (q:(complex)list)
                       (a:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0))) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (REWRITE_RULE [POLY_LINEAR_DIVIDES]))),4,3,8,14,13,31;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "poly p a = Cx(&0)")),4,3,8,11,14,13,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),4,3,8,11,12;
        ~((poly:(complex)list->complex->complex) (p:(complex)list)
          (a:complex) =
          (Cx:real->complex) ((real_of_num:num->real)0))
        ==> (LENGTH:(complex)list->num) (p:(complex)list) =
            (SUC:num->num) (d:num) /\
            ~((poly:(complex)list->complex->complex) (p:(complex)list) =
              (poly:(complex)list->complex->complex) [])
        ==> (?(n:num) (q:(complex)list).
                 (p:(complex)list) =
                 (mulexp:num->(complex)list->(complex)list->(complex)list)
                 (n:num)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                 (q:(complex)list) /\
                 ~((poly:(complex)list->complex->complex)
                   (q:(complex)list)
                   (a:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0))) [33]
        proof
          assume ~((poly:(complex)list->complex->complex)
                   (p:(complex)list)
                   (a:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)) [34];
          ~((poly:(complex)list->complex->complex) (p:(complex)list) =
            (poly:(complex)list->complex->complex) [])
          ==> (LENGTH:(complex)list->num) (p:(complex)list) =
              (SUC:num->num) (d:num)
          ==> (?(n:num) (q:(complex)list).
                   (p:(complex)list) =
                   (mulexp:num->(complex)list->(complex)list->(complex)list)
                   (n:num)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                   (q:(complex)list) /\
                   ~((poly:(complex)list->complex->complex)
                     (q:(complex)list)
                     (a:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0))) [35]
          proof
            assume ~((poly:(complex)list->complex->complex)
                     (p:(complex)list) =
                     (poly:(complex)list->complex->complex) []) [36];
            assume (LENGTH:(complex)list->num) (p:(complex)list) =
                   (SUC:num->num) (d:num) [37];
            (p:(complex)list) =
            (mulexp:num->(complex)list->(complex)list->(complex)list) 0
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
            (p:(complex)list) /\
            ~((poly:(complex)list->complex->complex) (p:(complex)list)
              (a:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0)) [38]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,8,34,37,36;
            ?(q:(complex)list).
                (p:(complex)list) =
                (mulexp:num->(complex)list->(complex)list->(complex)list)
                0
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
                (q:(complex)list) /\
                ~((poly:(complex)list->complex->complex)
                  (q:(complex)list)
                  (a:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0)) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:complex list")),4,3,8,34,37,36,38;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),4,3,8,34,37,36,39;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),4,3,8,34,35;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "poly p a = Cx(&0)")),4,3,8,10,33;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,3,8,9;
    !(d:num) (p:(complex)list).
        (LENGTH:(complex)list->num) (p:(complex)list) = (d:num) /\
        ~((poly:(complex)list->complex->complex) (p:(complex)list) =
          (poly:(complex)list->complex->complex) [])
        ==> (?(n:num) (q:(complex)list).
                 (p:(complex)list) =
                 (mulexp:num->(complex)list->(complex)list->(complex)list)
                 (n:num)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                 (q:(complex)list) /\
                 ~((poly:(complex)list->complex->complex)
                   (q:(complex)list)
                   (a:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0))) [40]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),4,3,6,7;
    (!(d:num) (p:(complex)list).
         (LENGTH:(complex)list->num) (p:(complex)list) = (d:num) /\
         ~((poly:(complex)list->complex->complex) (p:(complex)list) =
           (poly:(complex)list->complex->complex) [])
         ==> (?(n:num) (q:(complex)list).
                  (p:(complex)list) =
                  (mulexp:num->(complex)list->(complex)list->(complex)list)
                  (n:num)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                  (q:(complex)list) /\
                  ~((poly:(complex)list->complex->complex)
                    (q:(complex)list)
                    (a:complex) =
                    (Cx:real->complex) ((real_of_num:num->real)0))))
    ==> (!(d:num) (p:(complex)list).
             (LENGTH:(complex)list->num) (p:(complex)list) = (d:num) /\
             ~((poly:(complex)list->complex->complex) (p:(complex)list) =
               (poly:(complex)list->complex->complex) [])
             ==> (?(n:num).
                      (poly_divides:(complex)list->(complex)list->bool)
                      ((poly_exp:(complex)list->num->(complex)list)
                       [(complex_neg:complex->complex) (a:complex);
                        (Cx:real->complex) ((real_of_num:num->real)1)]
                      (n:num))
                      (p:(complex)list) /\
                      ~(poly_divides:(complex)list->(complex)list->bool)
                       ((poly_exp:(complex)list->num->(complex)list)
                        [(complex_neg:complex->complex) (a:complex);
                         (Cx:real->complex) ((real_of_num:num->real)1)]
                       ((SUC:num->num) (n:num)))
                       (p:(complex)list))) [41]
    proof
      assume !(d:num) (p:(complex)list).
                 (LENGTH:(complex)list->num) (p:(complex)list) =
                 (d:num) /\
                 ~((poly:(complex)list->complex->complex)
                   (p:(complex)list) =
                   (poly:(complex)list->complex->complex) [])
                 ==> (?(n:num) (q:(complex)list).
                          (p:(complex)list) =
                          (mulexp:num->(complex)list->(complex)list->(complex)list)
                          (n:num)
                          [(complex_neg:complex->complex) (a:complex);
                           (Cx:real->complex)
                           ((real_of_num:num->real)1)]
                          (q:(complex)list) /\
                          ~((poly:(complex)list->complex->complex)
                            (q:(complex)list)
                            (a:complex) =
                            (Cx:real->complex)
                            ((real_of_num:num->real)0))) [42];
      !(d:num) (p:(complex)list).
          (LENGTH:(complex)list->num) (p:(complex)list) = (d:num) /\
          ~((poly:(complex)list->complex->complex) (p:(complex)list) =
            (poly:(complex)list->complex->complex) [])
          ==> (?(n:num).
                   (poly_divides:(complex)list->(complex)list->bool)
                   ((poly_exp:(complex)list->num->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   (n:num))
                   (p:(complex)list) /\
                   ~(poly_divides:(complex)list->(complex)list->bool)
                    ((poly_exp:(complex)list->num->(complex)list)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    ((SUC:num->num) (n:num)))
                    (p:(complex)list)) [43]
      proof
        let d be num;
        let p be (complex)list;
        !(n:num) (s:(complex)list).
            ~((poly:(complex)list->complex->complex) (s:(complex)list)
              (a:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
            ==> (p:(complex)list) =
                (mulexp:num->(complex)list->(complex)list->(complex)list)
                (n:num)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
                (s:(complex)list)
            ==> (?(n:num).
                     (poly_divides:(complex)list->(complex)list->bool)
                     ((poly_exp:(complex)list->num->(complex)list)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                     (n:num))
                     (p:(complex)list) /\
                     ~(poly_divides:(complex)list->(complex)list->bool)
                      ((poly_exp:(complex)list->num->(complex)list)
                       [(complex_neg:complex->complex) (a:complex);
                        (Cx:real->complex) ((real_of_num:num->real)1)]
                      ((SUC:num->num) (n:num)))
                      (p:(complex)list)) [44]
        proof
          let n be num;
          let s be (complex)list;
          assume ~((poly:(complex)list->complex->complex)
                   (s:(complex)list)
                   (a:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)) [45];
          assume (p:(complex)list) =
                 (mulexp:num->(complex)list->(complex)list->(complex)list)
                 (n:num)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                 (s:(complex)list) [46];
          !(x:complex).
              (poly:(complex)list->complex->complex) (s:(complex)list)
              (x:complex) =
              (complex_mul:complex->complex->complex)
              ((complex_add:complex->complex->complex)
               ((Cx:real->complex) ((real_of_num:num->real)1))
              ((complex_mul:complex->complex->complex) (x:complex)
              ((Cx:real->complex) ((real_of_num:num->real)0))))
              ((poly:(complex)list->complex->complex) (s:(complex)list)
              (x:complex)) [47]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SIMPLE_COMPLEX_ARITH_TAC),4,3,42,46,45;
          (poly:(complex)list->complex->complex)
          ((mulexp:num->(complex)list->(complex)list->(complex)list) 0
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          (s:(complex)list)) =
          (poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           ((poly_exp:(complex)list->num->(complex)list)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
           0)
          (s:(complex)list)) [48]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [poly_exp; FUN_EQ_THM; POLY_MUL; poly]),4,3,42,46,45,47;
          !(n':num).
              (poly:(complex)list->complex->complex)
              ((mulexp:num->(complex)list->(complex)list->(complex)list)
               (n':num)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              (s:(complex)list)) =
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               (n':num))
              (s:(complex)list))
              ==> (poly:(complex)list->complex->complex)
                  ((mulexp:num->(complex)list->(complex)list->(complex)list)
                   ((SUC:num->num) (n':num))
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  (s:(complex)list)) =
                  (poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   ((poly_exp:(complex)list->num->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   ((SUC:num->num) (n':num)))
                  (s:(complex)list)) [49]
          proof
            let n' be num;
            assume (poly:(complex)list->complex->complex)
                   ((mulexp:num->(complex)list->(complex)list->(complex)list)
                    (n':num)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   (s:(complex)list)) =
                   (poly:(complex)list->complex->complex)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    ((poly_exp:(complex)list->num->(complex)list)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    (n':num))
                   (s:(complex)list)) [50];
            !(x:complex).
                (complex_mul:complex->complex->complex)
                ((complex_add:complex->complex->complex)
                 ((complex_neg:complex->complex) (a:complex))
                ((complex_mul:complex->complex->complex) (x:complex)
                ((complex_add:complex->complex->complex)
                 ((Cx:real->complex) ((real_of_num:num->real)1))
                ((complex_mul:complex->complex->complex) (x:complex)
                ((Cx:real->complex) ((real_of_num:num->real)0))))))
                ((complex_mul:complex->complex->complex)
                 ((poly:(complex)list->complex->complex)
                  ((poly_exp:(complex)list->num->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  (n':num))
                 (x:complex))
                ((poly:(complex)list->complex->complex)
                 (s:(complex)list)
                (x:complex))) =
                (complex_mul:complex->complex->complex)
                ((complex_mul:complex->complex->complex)
                 ((complex_add:complex->complex->complex)
                  ((complex_neg:complex->complex) (a:complex))
                 ((complex_mul:complex->complex->complex) (x:complex)
                 ((complex_add:complex->complex->complex)
                  ((Cx:real->complex) ((real_of_num:num->real)1))
                 ((complex_mul:complex->complex->complex) (x:complex)
                 ((Cx:real->complex) ((real_of_num:num->real)0))))))
                ((poly:(complex)list->complex->complex)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 (n':num))
                (x:complex)))
                ((poly:(complex)list->complex->complex)
                 (s:(complex)list)
                (x:complex)) [51]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SIMPLE_COMPLEX_ARITH_TAC),4,3,42,46,45,50;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [poly_exp; FUN_EQ_THM; POLY_MUL; poly]),4,3,42,46,45,50,51;
          !(n:num).
              (poly:(complex)list->complex->complex)
              ((mulexp:num->(complex)list->(complex)list->(complex)list)
               (n:num)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              (s:(complex)list)) =
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               (n:num))
              (s:(complex)list)) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (INDUCT_TAC),4,3,42,46,45,48,49;
          (poly:(complex)list->complex->complex)
          ((mulexp:num->(complex)list->(complex)list->(complex)list)
           (n:num)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          (s:(complex)list)) =
          (poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           ((poly_exp:(complex)list->num->(complex)list)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
           (n:num))
          (s:(complex)list)) [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),4,3,42,46,45,52;
          ?(q:(complex)list).
              (poly:(complex)list->complex->complex)
              ((mulexp:num->(complex)list->(complex)list->(complex)list)
               (n:num)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              (s:(complex)list)) =
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               (n:num))
              (q:(complex)list)) [54]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s:complex list")),4,3,42,46,45,53;
          !(r:(complex)list).
              (poly:(complex)list->complex->complex)
              ((mulexp:num->(complex)list->(complex)list->(complex)list)
               (n:num)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              (s:(complex)list)) =
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               ((SUC:num->num) (n:num)))
              (r:(complex)list))
              ==> (F:bool) [55]
          proof
            let r be (complex)list;
            (complex_mul:complex->complex->complex)
            ((complex_mul:complex->complex->complex)
             ((complex_add:complex->complex->complex)
              ((complex_neg:complex->complex) (a:complex))
             ((complex_mul:complex->complex->complex) (a:complex)
             ((complex_add:complex->complex->complex)
              ((Cx:real->complex) ((real_of_num:num->real)1))
             ((complex_mul:complex->complex->complex) (a:complex)
             ((Cx:real->complex) ((real_of_num:num->real)0))))))
            ((complex_add:complex->complex->complex)
             ((Cx:real->complex) ((real_of_num:num->real)1))
            ((complex_mul:complex->complex->complex) (a:complex)
            ((Cx:real->complex) ((real_of_num:num->real)0)))))
            ((poly:(complex)list->complex->complex) (r:(complex)list)
            (a:complex)) =
            (Cx:real->complex) ((real_of_num:num->real)0) [56]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SIMPLE_COMPLEX_ARITH_TAC),4,3,42,46;
            (poly:(complex)list->complex->complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             ((SUC:num->num) 0))
            (r:(complex)list))
            (a:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0) [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [poly; poly_exp; POLY_MUL]),4,3,42,46,56;
            (poly:(complex)list->complex->complex) (s:(complex)list) =
            (poly:(complex)list->complex->complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             ((SUC:num->num) 0))
            (r:(complex)list))
            ==> (poly:(complex)list->complex->complex)
                (s:(complex)list)
                (a:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0) [58]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,42,46,57;
            ~ ~((poly:(complex)list->complex->complex)
                (s:(complex)list) =
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 ((SUC:num->num) 0))
                (r:(complex)list)))
            ==> ~ ~((poly:(complex)list->complex->complex)
                    (s:(complex)list)
                    (a:complex) =
                    (Cx:real->complex) ((real_of_num:num->real)0)) [59]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC []),4,3,42,46,58;
            ~((poly:(complex)list->complex->complex) (s:(complex)list)
              (a:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
            ==> ~((poly:(complex)list->complex->complex)
                  (s:(complex)list) =
                  (poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   ((poly_exp:(complex)list->num->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   ((SUC:num->num) 0))
                  (r:(complex)list))) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),4,3,42,46,59;
            ~((poly:(complex)list->complex->complex) (s:(complex)list) =
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               ((SUC:num->num) 0))
              (r:(complex)list))) [61]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(poly s a = Cx(&0))")),4,3,42,46,45,60;
            (poly:(complex)list->complex->complex)
            ((mulexp:num->(complex)list->(complex)list->(complex)list)
             0
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            (s:(complex)list)) =
            (poly:(complex)list->complex->complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             ((SUC:num->num) 0))
            (r:(complex)list))
            ==> (F:bool) [62]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,42,46,45,61;
            !(n':num).
                ((poly:(complex)list->complex->complex)
                 ((mulexp:num->(complex)list->(complex)list->(complex)list)
                  (n':num)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 (s:(complex)list)) =
                 (poly:(complex)list->complex->complex)
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  ((poly_exp:(complex)list->num->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((SUC:num->num) (n':num)))
                 (r:(complex)list))
                 ==> (F:bool))
                ==> (poly:(complex)list->complex->complex)
                    ((mulexp:num->(complex)list->(complex)list->(complex)list)
                     ((SUC:num->num) (n':num))
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    (s:(complex)list)) =
                    (poly:(complex)list->complex->complex)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     ((poly_exp:(complex)list->num->(complex)list)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                     ((SUC:num->num) ((SUC:num->num) (n':num))))
                    (r:(complex)list))
                ==> (F:bool) [63]
            proof
              let n' be num;
              assume (poly:(complex)list->complex->complex)
                     ((mulexp:num->(complex)list->(complex)list->(complex)list)
                      (n':num)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                     (s:(complex)list)) =
                     (poly:(complex)list->complex->complex)
                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                      ((poly_exp:(complex)list->num->(complex)list)
                       [(complex_neg:complex->complex) (a:complex);
                        (Cx:real->complex) ((real_of_num:num->real)1)]
                      ((SUC:num->num) (n':num)))
                     (r:(complex)list))
                     ==> (F:bool) [64];
              ~((complex_add:complex->complex->complex)
                ((complex_neg:complex->complex) (a:complex))
                ((complex_mul:complex->complex->complex)
                 ((complex_add:complex->complex->complex) (a:complex)
                 ((Cx:real->complex) ((real_of_num:num->real)1)))
                ((complex_add:complex->complex->complex)
                 ((Cx:real->complex) ((real_of_num:num->real)1))
                ((complex_mul:complex->complex->complex)
                 ((complex_add:complex->complex->complex) (a:complex)
                 ((Cx:real->complex) ((real_of_num:num->real)1)))
                ((Cx:real->complex) ((real_of_num:num->real)0))))) =
                (Cx:real->complex) ((real_of_num:num->real)0)) [65]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SIMPLE_COMPLEX_ARITH_TAC),4,3,42,46,45,64;
              (poly:(complex)list->complex->complex)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
              ((complex_add:complex->complex->complex) (a:complex)
              ((Cx:real->complex) ((real_of_num:num->real)1))) =
              (poly:(complex)list->complex->complex) []
              ((complex_add:complex->complex->complex) (a:complex)
              ((Cx:real->complex) ((real_of_num:num->real)1)))
              ==> (F:bool) [66]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [poly]),4,3,42,46,45,64,65;
              ~(!(x:complex).
                    (poly:(complex)list->complex->complex)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                    (x:complex) =
                    (poly:(complex)list->complex->complex) []
                    (x:complex)) [67]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "(complex_add:complex->complex->complex) (a:complex)\n((Cx:real->complex) ((real_of_num:num->real)1))")))),4,3,42,46,45,64,66;
              ~((poly:(complex)list->complex->complex)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)] =
                (poly:(complex)list->complex->complex) []) [68]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),4,3,42,46,45,64,67;
              (F:bool) ==> (F:bool) [69]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC []),4,3,42,46,45,64;
              ~((poly:(complex)list->complex->complex)
                ((mulexp:num->(complex)list->(complex)list->(complex)list)
                 (n':num)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                (s:(complex)list)) =
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 ((SUC:num->num) (n':num)))
                (r:(complex)list))) [70]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),4,3,42,46,45,64,69;
              ~((poly:(complex)list->complex->complex)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)] =
                (poly:(complex)list->complex->complex) []) /\
              ~((poly:(complex)list->complex->complex)
                ((mulexp:num->(complex)list->(complex)list->(complex)list)
                 (n':num)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                (s:(complex)list)) =
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 ((SUC:num->num) (n':num)))
                (r:(complex)list))) [71]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,42,46,45,64,68,70;
              ~((poly:(complex)list->complex->complex)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)] =
                (poly:(complex)list->complex->complex) [] \/
                (poly:(complex)list->complex->complex)
                ((mulexp:num->(complex)list->(complex)list->(complex)list)
                 (n':num)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                (s:(complex)list)) =
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 ((SUC:num->num) (n':num)))
                (r:(complex)list))) [72]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DE_MORGAN_THM]),4,3,42,46,45,64,71;
              ~((poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                ((mulexp:num->(complex)list->(complex)list->(complex)list)
                 (n':num)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                (s:(complex)list))) =
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 ((SUC:num->num) (n':num))))
                (r:(complex)list))) [73]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM POLY_MUL_ASSOC; POLY_MUL_LCANCEL]),4,3,42,46,45,64,72;
              ~((poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                ((mulexp:num->(complex)list->(complex)list->(complex)list)
                 (n':num)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                (s:(complex)list))) =
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 ((SUC:num->num) ((SUC:num->num) (n':num))))
                (r:(complex)list))) [74]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [poly_exp]),4,3,42,46,45,64,73;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,42,46,45,64,74;
            !(n:num).
                (poly:(complex)list->complex->complex)
                ((mulexp:num->(complex)list->(complex)list->(complex)list)
                 (n:num)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                (s:(complex)list)) =
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 ((SUC:num->num) (n:num)))
                (r:(complex)list))
                ==> (F:bool) [75]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (INDUCT_TAC),4,3,42,46,45,62,63;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),4,3,42,46,45,75;
          ~(?(q:(complex)list).
                (poly:(complex)list->complex->complex)
                ((mulexp:num->(complex)list->(complex)list->(complex)list)
                 (n:num)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                (s:(complex)list)) =
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 ((SUC:num->num) (n:num)))
                (q:(complex)list))) [76]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:complex list") MP_TAC)),4,3,42,46,45,55;
          (?(q:(complex)list).
               (poly:(complex)list->complex->complex)
               ((mulexp:num->(complex)list->(complex)list->(complex)list)
                (n:num)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               (s:(complex)list)) =
               (poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                ((poly_exp:(complex)list->num->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                (n:num))
               (q:(complex)list))) /\
          ~(?(q:(complex)list).
                (poly:(complex)list->complex->complex)
                ((mulexp:num->(complex)list->(complex)list->(complex)list)
                 (n:num)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                (s:(complex)list)) =
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 ((SUC:num->num) (n:num)))
                (q:(complex)list))) [77]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,42,46,45,54,76;
          (poly_divides:(complex)list->(complex)list->bool)
          ((poly_exp:(complex)list->num->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          (n:num))
          ((mulexp:num->(complex)list->(complex)list->(complex)list)
           (n:num)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          (s:(complex)list)) /\
          ~(poly_divides:(complex)list->(complex)list->bool)
           ((poly_exp:(complex)list->num->(complex)list)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
           ((SUC:num->num) (n:num)))
           ((mulexp:num->(complex)list->(complex)list->(complex)list)
            (n:num)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
           (s:(complex)list)) [78]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),4,3,42,46,45,77;
          (poly_divides:(complex)list->(complex)list->bool)
          ((poly_exp:(complex)list->num->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          (n:num))
          (p:(complex)list) /\
          ~(poly_divides:(complex)list->(complex)list->bool)
           ((poly_exp:(complex)list->num->(complex)list)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
           ((SUC:num->num) (n:num)))
           (p:(complex)list) [79]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,42,46,45,78;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n:num")),4,3,42,46,45,79;
        (?(n:num) (q:(complex)list).
             (p:(complex)list) =
             (mulexp:num->(complex)list->(complex)list->(complex)list)
             (n:num)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
             (q:(complex)list) /\
             ~((poly:(complex)list->complex->complex) (q:(complex)list)
               (a:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)))
        ==> (?(n:num).
                 (poly_divides:(complex)list->(complex)list->bool)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 (n:num))
                 (p:(complex)list) /\
                 ~(poly_divides:(complex)list->(complex)list->bool)
                  ((poly_exp:(complex)list->num->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((SUC:num->num) (n:num)))
                  (p:(complex)list)) [80]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "n:num")
     (X_CHOOSE_THEN (parse_term "s:complex list") STRIP_ASSUME_TAC))),4,3,42,44;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),4,3,42,80;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT GEN_TAC),4,3,42,43;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!(d:num) (p:(complex)list).\n    (LENGTH:(complex)list->num) (p:(complex)list) = (d:num) /\\\n    ~((poly:(complex)list->complex->complex) (p:(complex)list) =\n      (poly:(complex)list->complex->complex) [])\n    ==> (?(n:num) (q:(complex)list).\n             (p:(complex)list) =\n             (mulexp:num->(complex)list->(complex)list->(complex)list)\n             (n:num)\n             [(complex_neg:complex->complex) (a:complex);\n              (Cx:real->complex) ((real_of_num:num->real)1)]\n             (q:(complex)list) /\\\n             ~((poly:(complex)list->complex->complex) (q:(complex)list)\n               (a:complex) =\n               (Cx:real->complex) ((real_of_num:num->real)0)))")
  MP_TAC),4,3,40,41;
qed
  by MIZ3_HOL_BRANCHES [] 1 ((o) STRIP_ASSUME_TAC (prove_recursive_functions_exist num_RECURSION)
  (parse_term
     "(!(p:(complex)list) (q:(complex)list).\n     (mulexp:num->(complex)list->(complex)list->(complex)list) 0\n     (p:(complex)list)\n     (q:(complex)list) =\n     (q:(complex)list)) /\\\n(!(p:(complex)list) (q:(complex)list) (n:num).\n     (mulexp:num->(complex)list->(complex)list->(complex)list)\n     ((SUC:num->num) (n:num))\n     (p:(complex)list)\n     (q:(complex)list) =\n     (poly_mul:(complex)list->(complex)list->(complex)list) (p:(complex)list)\n     ((mulexp:num->(complex)list->(complex)list->(complex)list) (n:num)\n      (p:(complex)list)\n     (q:(complex)list)))")),2;
|miz}));;

let POLY_ORDER = Miz3_inline.prove
 (`!p a. ~(poly p = poly [])
         ==> ?!n. ([--a; Cx(&1)] exp n) divides p /\
                      ~(([--a; Cx(&1)] exp (SUC n)) divides p)`,
  ("@binding:Complex/cpoly.ml:541:4:POLY_ORDER:0", {miz|!(p:(complex)list) (a:complex).
    ~((poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) [])
    ==> (?!(n:num).
             (poly_divides:(complex)list->(complex)list->bool)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (n:num))
             (p:(complex)list) /\
             ~(poly_divides:(complex)list->(complex)list->bool)
              ((poly_exp:(complex)list->num->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              ((SUC:num->num) (n:num)))
              (p:(complex)list)) [1] by MESON_TAC [POLY_ORDER_EXISTS; POLY_EXP_DIVIDES; LE_SUC_LT; LT_CASES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of order.                                                      *)
(* ------------------------------------------------------------------------- *)

let order = new_definition
  `order a p = @n. ([--a; Cx(&1)] exp n) divides p /\
                   ~(([--a; Cx(&1)] exp (SUC n)) divides p)`;;

let ORDER = Miz3_inline.prove
 (`!p a n. ([--a; Cx(&1)] exp n) divides p /\
           ~(([--a; Cx(&1)] exp (SUC n)) divides p) <=>
           (n = order a p) /\
           ~(poly p = poly [])`,
  ("@binding:Complex/cpoly.ml:555:4:ORDER:0", {miz|!(p:(complex)list) (a:complex) (n:num).
    ((poly_divides:(complex)list->(complex)list->bool)
     ((poly_exp:(complex)list->num->(complex)list)
      [(complex_neg:complex->complex) (a:complex);
       (Cx:real->complex) ((real_of_num:num->real)1)]
     (n:num))
     (p:(complex)list) /\
     ~(poly_divides:(complex)list->(complex)list->bool)
      ((poly_exp:(complex)list->num->(complex)list)
       [(complex_neg:complex->complex) (a:complex);
        (Cx:real->complex) ((real_of_num:num->real)1)]
      ((SUC:num->num) (n:num)))
      (p:(complex)list)) =
    ((n:num) =
     (order:complex->(complex)list->num) (a:complex) (p:(complex)list) /\
     ~((poly:(complex)list->complex->complex) (p:(complex)list) =
       (poly:(complex)list->complex->complex) [])) [1]
proof
  !(n:num) (a:complex) (p:(complex)list).
      ((poly_divides:(complex)list->(complex)list->bool)
       ((poly_exp:(complex)list->num->(complex)list)
        [(complex_neg:complex->complex) (a:complex);
         (Cx:real->complex) ((real_of_num:num->real)1)]
       (n:num))
       (p:(complex)list) /\
       ~(poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        ((SUC:num->num) (n:num)))
        (p:(complex)list)) =
      ((n:num) =
       (order:complex->(complex)list->num) (a:complex)
       (p:(complex)list) /\
       ~((poly:(complex)list->complex->complex) (p:(complex)list) =
         (poly:(complex)list->complex->complex) [])) [2]
  proof
    let n be num;
    let a be complex;
    let p be (complex)list;
    ~(poly_divides:(complex)list->(complex)list->bool)
     ((poly_exp:(complex)list->num->(complex)list)
      [(complex_neg:complex->complex) (a:complex);
       (Cx:real->complex) ((real_of_num:num->real)1)]
     ((SUC:num->num) (n:num)))
     (p:(complex)list)
    ==> (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        (n:num))
        (p:(complex)list)
    ==> (n:num) =
        (@(n:num).
             (poly_divides:(complex)list->(complex)list->bool)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (n:num))
             (p:(complex)list) /\
             ~(poly_divides:(complex)list->(complex)list->bool)
              ((poly_exp:(complex)list->num->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              ((SUC:num->num) (n:num)))
              (p:(complex)list)) /\
        ~((poly:(complex)list->complex->complex) (p:(complex)list) =
          (poly:(complex)list->complex->complex) []) [3]
    proof
      assume ~(poly_divides:(complex)list->(complex)list->bool)
              ((poly_exp:(complex)list->num->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              ((SUC:num->num) (n:num)))
              (p:(complex)list) [4];
      assume (poly_divides:(complex)list->(complex)list->bool)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (n:num))
             (p:(complex)list) [5];
      (poly:(complex)list->complex->complex) [] =
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       ((poly_exp:(complex)list->num->(complex)list)
        [(complex_neg:complex->complex) (a:complex);
         (Cx:real->complex) ((real_of_num:num->real)1)]
       ((SUC:num->num) (n:num)))
      []) [6]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; poly; COMPLEX_MUL_RZERO]),5;
      ?(q:(complex)list).
          (poly:(complex)list->complex->complex) [] =
          (poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           ((poly_exp:(complex)list->num->(complex)list)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
           ((SUC:num->num) (n:num)))
          (q:(complex)list)) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "[]:complex list")),5,6;
      (poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) []
      ==> (?(q:(complex)list).
               (poly:(complex)list->complex->complex) (p:(complex)list) =
               (poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                ((poly_exp:(complex)list->num->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                ((SUC:num->num) (n:num)))
               (q:(complex)list))) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),5,7;
      ~ ~((poly:(complex)list->complex->complex) (p:(complex)list) =
          (poly:(complex)list->complex->complex) [])
      ==> ~ ~(poly_divides:(complex)list->(complex)list->bool)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             ((SUC:num->num) (n:num)))
             (p:(complex)list) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [divides]),5,8;
      ~(poly_divides:(complex)list->(complex)list->bool)
       ((poly_exp:(complex)list->num->(complex)list)
        [(complex_neg:complex->complex) (a:complex);
         (Cx:real->complex) ((real_of_num:num->real)1)]
       ((SUC:num->num) (n:num)))
       (p:(complex)list)
      ==> ~((poly:(complex)list->complex->complex) (p:(complex)list) =
            (poly:(complex)list->complex->complex) []) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC CONTRAPOS_CONV),5,9;
      ~((poly:(complex)list->complex->complex) (p:(complex)list) =
        (poly:(complex)list->complex->complex) []) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_neg)) concl)),5,4,10;
      ~((poly:(complex)list->complex->complex) (p:(complex)list) =
        (poly:(complex)list->complex->complex) [])
      ==> (n:num) =
          (@(n:num).
               (poly_divides:(complex)list->(complex)list->bool)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               (n:num))
               (p:(complex)list) /\
               ~(poly_divides:(complex)list->(complex)list->bool)
                ((poly_exp:(complex)list->num->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                ((SUC:num->num) (n:num)))
                (p:(complex)list)) /\
          ~((poly:(complex)list->complex->complex) (p:(complex)list) =
            (poly:(complex)list->complex->complex) []) [12]
      proof
        assume ~((poly:(complex)list->complex->complex) (p:(complex)list) =
               (poly:(complex)list->complex->complex) []) [13];
        !(y:num).
            ((poly_divides:(complex)list->(complex)list->bool)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (y:num))
             (p:(complex)list) /\
             ~(poly_divides:(complex)list->(complex)list->bool)
              ((poly_exp:(complex)list->num->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              ((SUC:num->num) (y:num)))
              (p:(complex)list)) =
            (y:num) =
            (n:num) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [POLY_ORDER]),5,4,13;
        !(y:num).
            (\(n:num).
                 (poly_divides:(complex)list->(complex)list->bool)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 (n:num))
                 (p:(complex)list) /\
                 ~(poly_divides:(complex)list->(complex)list->bool)
                  ((poly_exp:(complex)list->num->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((SUC:num->num) (n:num)))
                  (p:(complex)list))
            (y:num) =
            (y:num) =
            (n:num) [15]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [])),5,4,13,14;
        (@(n:num).
             (poly_divides:(complex)list->(complex)list->bool)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (n:num))
             (p:(complex)list) /\
             ~(poly_divides:(complex)list->(complex)list->bool)
              ((poly_exp:(complex)list->num->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              ((SUC:num->num) (n:num)))
              (p:(complex)list)) =
        (n:num) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),5,4,13,15;
        (n:num) =
        (@(n:num).
             (poly_divides:(complex)list->(complex)list->bool)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (n:num))
             (p:(complex)list) /\
             ~(poly_divides:(complex)list->(complex)list->bool)
              ((poly_exp:(complex)list->num->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              ((SUC:num->num) (n:num)))
              (p:(complex)list)) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC SYM_CONV),5,4,13,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,13,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "~(poly p = poly [])") ASSUME_TAC),5,4,11,12;
    (poly_divides:(complex)list->(complex)list->bool)
    ((poly_exp:(complex)list->num->(complex)list)
     [(complex_neg:complex->complex) (a:complex);
      (Cx:real->complex) ((real_of_num:num->real)1)]
    (n:num))
    (p:(complex)list) /\
    ~(poly_divides:(complex)list->(complex)list->bool)
     ((poly_exp:(complex)list->num->(complex)list)
      [(complex_neg:complex->complex) (a:complex);
       (Cx:real->complex) ((real_of_num:num->real)1)]
     ((SUC:num->num) (n:num)))
     (p:(complex)list)
    ==> (n:num) =
        (@(n:num).
             (poly_divides:(complex)list->(complex)list->bool)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (n:num))
             (p:(complex)list) /\
             ~(poly_divides:(complex)list->(complex)list->bool)
              ((poly_exp:(complex)list->num->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              ((SUC:num->num) (n:num)))
              (p:(complex)list)) /\
        ~((poly:(complex)list->complex->complex) (p:(complex)list) =
          (poly:(complex)list->complex->complex) []) [18]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
    ~((poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) [])
    ==> (n:num) =
        (@(n:num).
             (poly_divides:(complex)list->(complex)list->bool)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (n:num))
             (p:(complex)list) /\
             ~(poly_divides:(complex)list->(complex)list->bool)
              ((poly_exp:(complex)list->num->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              ((SUC:num->num) (n:num)))
              (p:(complex)list))
    ==> (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        (n:num))
        (p:(complex)list) /\
        ~(poly_divides:(complex)list->(complex)list->bool)
         ((poly_exp:(complex)list->num->(complex)list)
          [(complex_neg:complex->complex) (a:complex);
           (Cx:real->complex) ((real_of_num:num->real)1)]
         ((SUC:num->num) (n:num)))
         (p:(complex)list) [19]
    proof
      assume ~((poly:(complex)list->complex->complex) (p:(complex)list) =
               (poly:(complex)list->complex->complex) []) [20];
      assume (n:num) =
             (@(n:num).
                  (poly_divides:(complex)list->(complex)list->bool)
                  ((poly_exp:(complex)list->num->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  (n:num))
                  (p:(complex)list) /\
                  ~(poly_divides:(complex)list->(complex)list->bool)
                   ((poly_exp:(complex)list->num->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   ((SUC:num->num) (n:num)))
                   (p:(complex)list)) [21];
      ?(n:num).
          (poly_divides:(complex)list->(complex)list->bool)
          ((poly_exp:(complex)list->num->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          (n:num))
          (p:(complex)list) /\
          ~(poly_divides:(complex)list->(complex)list->bool)
           ((poly_exp:(complex)list->num->(complex)list)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
           ((SUC:num->num) (n:num)))
           (p:(complex)list) [22]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [POLY_ORDER]),21,20;
      (poly_divides:(complex)list->(complex)list->bool)
      ((poly_exp:(complex)list->num->(complex)list)
       [(complex_neg:complex->complex) (a:complex);
        (Cx:real->complex) ((real_of_num:num->real)1)]
      (@(n:num).
           (poly_divides:(complex)list->(complex)list->bool)
           ((poly_exp:(complex)list->num->(complex)list)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
           (n:num))
           (p:(complex)list) /\
           ~(poly_divides:(complex)list->(complex)list->bool)
            ((poly_exp:(complex)list->num->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            ((SUC:num->num) (n:num)))
            (p:(complex)list)))
      (p:(complex)list) /\
      ~(poly_divides:(complex)list->(complex)list->bool)
       ((poly_exp:(complex)list->num->(complex)list)
        [(complex_neg:complex->complex) (a:complex);
         (Cx:real->complex) ((real_of_num:num->real)1)]
       ((SUC:num->num)
       (@(n:num).
            (poly_divides:(complex)list->(complex)list->bool)
            ((poly_exp:(complex)list->num->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            (n:num))
            (p:(complex)list) /\
            ~(poly_divides:(complex)list->(complex)list->bool)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             ((SUC:num->num) (n:num)))
             (p:(complex)list))))
       (p:(complex)list) [23]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC SELECT_CONV),21,20,22;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_ASM_REWRITE_TAC []),21,20,23;
    (n:num) =
    (@(n:num).
         (poly_divides:(complex)list->(complex)list->bool)
         ((poly_exp:(complex)list->num->(complex)list)
          [(complex_neg:complex->complex) (a:complex);
           (Cx:real->complex) ((real_of_num:num->real)1)]
         (n:num))
         (p:(complex)list) /\
         ~(poly_divides:(complex)list->(complex)list->bool)
          ((poly_exp:(complex)list->num->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          ((SUC:num->num) (n:num)))
          (p:(complex)list)) /\
    ~((poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) [])
    ==> (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        (n:num))
        (p:(complex)list) /\
        ~(poly_divides:(complex)list->(complex)list->bool)
         ((poly_exp:(complex)list->num->(complex)list)
          [(complex_neg:complex->complex) (a:complex);
           (Cx:real->complex) ((real_of_num:num->real)1)]
         ((SUC:num->num) (n:num)))
         (p:(complex)list) [24] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),19;
    ((poly_divides:(complex)list->(complex)list->bool)
     ((poly_exp:(complex)list->num->(complex)list)
      [(complex_neg:complex->complex) (a:complex);
       (Cx:real->complex) ((real_of_num:num->real)1)]
     (n:num))
     (p:(complex)list) /\
     ~(poly_divides:(complex)list->(complex)list->bool)
      ((poly_exp:(complex)list->num->(complex)list)
       [(complex_neg:complex->complex) (a:complex);
        (Cx:real->complex) ((real_of_num:num->real)1)]
      ((SUC:num->num) (n:num)))
      (p:(complex)list)) =
    ((n:num) =
     (@(n:num).
          (poly_divides:(complex)list->(complex)list->bool)
          ((poly_exp:(complex)list->num->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          (n:num))
          (p:(complex)list) /\
          ~(poly_divides:(complex)list->(complex)list->bool)
           ((poly_exp:(complex)list->num->(complex)list)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
           ((SUC:num->num) (n:num)))
           (p:(complex)list)) /\
     ~((poly:(complex)list->complex->complex) (p:(complex)list) =
       (poly:(complex)list->complex->complex) [])) [25]
      by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),18,24;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [order]),25;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let ORDER_THM = Miz3_inline.prove
 (`!p a. ~(poly p = poly [])
         ==> ([--a; Cx(&1)] exp (order a p)) divides p /\
             ~(([--a; Cx(&1)] exp (SUC(order a p))) divides p)`,
  ("@binding:Complex/cpoly.ml:572:4:ORDER_THM:0", {miz|!(p:(complex)list) (a:complex).
    ~((poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) [])
    ==> (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        ((order:complex->(complex)list->num) (a:complex)
        (p:(complex)list)))
        (p:(complex)list) /\
        ~(poly_divides:(complex)list->(complex)list->bool)
         ((poly_exp:(complex)list->num->(complex)list)
          [(complex_neg:complex->complex) (a:complex);
           (Cx:real->complex) ((real_of_num:num->real)1)]
         ((SUC:num->num)
         ((order:complex->(complex)list->num) (a:complex)
         (p:(complex)list))))
         (p:(complex)list) [1] by MESON_TAC [ORDER];
|miz}));;

let ORDER_UNIQUE = Miz3_inline.prove
 (`!p a n. ~(poly p = poly []) /\
           ([--a; Cx(&1)] exp n) divides p /\
           ~(([--a; Cx(&1)] exp (SUC n)) divides p)
           ==> (n = order a p)`,
  ("@binding:Complex/cpoly.ml:578:4:ORDER_UNIQUE:0", {miz|!(p:(complex)list) (a:complex) (n:num).
    ~((poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) []) /\
    (poly_divides:(complex)list->(complex)list->bool)
    ((poly_exp:(complex)list->num->(complex)list)
     [(complex_neg:complex->complex) (a:complex);
      (Cx:real->complex) ((real_of_num:num->real)1)]
    (n:num))
    (p:(complex)list) /\
    ~(poly_divides:(complex)list->(complex)list->bool)
     ((poly_exp:(complex)list->num->(complex)list)
      [(complex_neg:complex->complex) (a:complex);
       (Cx:real->complex) ((real_of_num:num->real)1)]
     ((SUC:num->num) (n:num)))
     (p:(complex)list)
    ==> (n:num) =
        (order:complex->(complex)list->num) (a:complex)
        (p:(complex)list) [1] by MESON_TAC [ORDER];
|miz}));;

let ORDER_POLY = Miz3_inline.prove
 (`!p q a. (poly p = poly q) ==> (order a p = order a q)`,
  ("@binding:Complex/cpoly.ml:585:4:ORDER_POLY:0", {miz|!(p:(complex)list) (q:(complex)list) (a:complex). (poly p = poly q ==> order a p = order a q)
proof
  let p q be (complex)list;
  let a be complex;
  assume poly p = poly q [hyp];
qed by ASM_REWRITE_TAC [order; divides; FUN_EQ_THM; POLY_MUL], hyp;
|miz}));;

let ORDER_ROOT = Miz3_inline.prove
 (`!p a. (poly p a = Cx(&0)) <=> (poly p = poly []) \/ ~(order a p = 0)`,
  ("@binding:Complex/cpoly.ml:590:4:ORDER_ROOT:0", {miz|!(p:(complex)list) (a:complex).
    ((poly:(complex)list->complex->complex) (p:(complex)list)
     (a:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0)) =
    ((poly:(complex)list->complex->complex) (p:(complex)list) =
     (poly:(complex)list->complex->complex) [] \/
     ~((order:complex->(complex)list->num) (a:complex)
       (p:(complex)list) =
       0)) [1]
proof
  !(a:complex) (p:(complex)list).
      ((poly:(complex)list->complex->complex) (p:(complex)list)
       (a:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)) =
      ((poly:(complex)list->complex->complex) (p:(complex)list) =
       (poly:(complex)list->complex->complex) [] \/
       ~((order:complex->(complex)list->num) (a:complex)
         (p:(complex)list) =
         0)) [2]
  proof
    let a be complex;
    let p be (complex)list;
    (poly:(complex)list->complex->complex) (p:(complex)list) =
    (poly:(complex)list->complex->complex) []
    ==> ((poly:(complex)list->complex->complex) (p:(complex)list)
         (a:complex) =
         (Cx:real->complex) ((real_of_num:num->real)0)) =
        ((poly:(complex)list->complex->complex) (p:(complex)list) =
         (poly:(complex)list->complex->complex) [] \/
         ~((order:complex->(complex)list->num) (a:complex)
           (p:(complex)list) =
           0)) [3]
    proof
      assume (poly:(complex)list->complex->complex) (p:(complex)list) =
             (poly:(complex)list->complex->complex) [] [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [poly]),4;
    ~((poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) [])
    ==> ((poly:(complex)list->complex->complex) (p:(complex)list)
         (a:complex) =
         (Cx:real->complex) ((real_of_num:num->real)0)) =
        ((poly:(complex)list->complex->complex) (p:(complex)list) =
         (poly:(complex)list->complex->complex) [] \/
         ~((order:complex->(complex)list->num) (a:complex)
           (p:(complex)list) =
           0)) [5]
    proof
      assume ~((poly:(complex)list->complex->complex) (p:(complex)list) =
               (poly:(complex)list->complex->complex) []) [6];
      (p:(complex)list) = []
      ==> (p:(complex)list) = [] \/
          (?(q:(complex)list).
               (p:(complex)list) =
               (poly_mul:(complex)list->(complex)list->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
               (q:(complex)list))
      ==> ~((order:complex->(complex)list->num) (a:complex)
            (p:(complex)list) =
            0) [7]
      proof
        assume (p:(complex)list) = [] [8];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),6,8;
      ~((p:(complex)list) = [])
      ==> (p:(complex)list) = [] \/
          (?(q:(complex)list).
               (p:(complex)list) =
               (poly_mul:(complex)list->(complex)list->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
               (q:(complex)list))
      ==> ~((order:complex->(complex)list->num) (a:complex)
            (p:(complex)list) =
            0) [9]
      proof
        assume ~((p:(complex)list) = []) [10];
        !(q:(complex)list).
            ~((poly_mul:(complex)list->(complex)list->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
              (q:(complex)list) =
              [])
            ==> ~((poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  (q:(complex)list)) =
                  (poly:(complex)list->complex->complex) [])
            ==> ~((order:complex->(complex)list->num) (a:complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  (q:(complex)list)) =
                  0) [11]
        proof
          let q be (complex)list;
          assume ~((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                   (q:(complex)list) =
                   []) [12];
          assume ~((poly:(complex)list->complex->complex)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   (q:(complex)list)) =
                   (poly:(complex)list->complex->complex) []) [13];
          (order:complex->(complex)list->num) (a:complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          (q:(complex)list)) =
          0
          ==> (F:bool) [14]
          proof
            assume (order:complex->(complex)list->num) (a:complex)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                   (q:(complex)list)) =
                   0 [15];
            !(x:complex).
                (complex_mul:complex->complex->complex)
                ((complex_add:complex->complex->complex)
                 ((complex_neg:complex->complex) (a:complex))
                ((complex_mul:complex->complex->complex) (x:complex)
                ((complex_add:complex->complex->complex)
                 ((Cx:real->complex) ((real_of_num:num->real)1))
                ((complex_mul:complex->complex->complex) (x:complex)
                ((Cx:real->complex) ((real_of_num:num->real)0))))))
                ((poly:(complex)list->complex->complex)
                 (q:(complex)list)
                (x:complex)) =
                (complex_mul:complex->complex->complex)
                ((complex_mul:complex->complex->complex)
                 ((complex_add:complex->complex->complex)
                  ((complex_neg:complex->complex) (a:complex))
                 ((complex_mul:complex->complex->complex) (x:complex)
                 ((complex_add:complex->complex->complex)
                  ((Cx:real->complex) ((real_of_num:num->real)1))
                 ((complex_mul:complex->complex->complex) (x:complex)
                 ((Cx:real->complex) ((real_of_num:num->real)0))))))
                ((complex_add:complex->complex->complex)
                 ((Cx:real->complex) ((real_of_num:num->real)1))
                ((complex_mul:complex->complex->complex) (x:complex)
                ((Cx:real->complex) ((real_of_num:num->real)0)))))
                ((poly:(complex)list->complex->complex)
                 (q:(complex)list)
                (x:complex)) [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMPLE_COMPLEX_ARITH_TAC),13,12,15;
            (poly:(complex)list->complex->complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            (q:(complex)list)) =
            (poly:(complex)list->complex->complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             [(Cx:real->complex) ((real_of_num:num->real)1)])
            (q:(complex)list)) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; poly]),13,12,15,16;
            ?(q':(complex)list).
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                (q:(complex)list)) =
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 [(Cx:real->complex) ((real_of_num:num->real)1)])
                (q':(complex)list)) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "q:complex list")),13,12,15,17;
            (poly_divides:(complex)list->(complex)list->bool)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            [(Cx:real->complex) ((real_of_num:num->real)1)])
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            (q:(complex)list)) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [divides]),13,12,15,18;
            ~(poly_divides:(complex)list->(complex)list->bool)
             [(Cx:real->complex) ((real_of_num:num->real)1)]
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (q:(complex)list)) \/
            (poly_divides:(complex)list->(complex)list->bool)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            [(Cx:real->complex) ((real_of_num:num->real)1)])
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            (q:(complex)list)) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ2_TAC),13,12,15,19;
            (poly_divides:(complex)list->(complex)list->bool)
            ((poly_exp:(complex)list->num->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            ((order:complex->(complex)list->num) (a:complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            (q:(complex)list))))
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            (q:(complex)list)) /\
            ~(poly_divides:(complex)list->(complex)list->bool)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             ((SUC:num->num)
             ((order:complex->(complex)list->num) (a:complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (q:(complex)list)))))
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (q:(complex)list))
            ==> (F:bool) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [poly_exp; DE_MORGAN_THM]),13,12,15,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "a:complex"))) (MATCH_MP ORDER_THM))),13,12,15,21;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),13,12,14;
        (?(q:(complex)list).
             (p:(complex)list) =
             (poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
             (q:(complex)list))
        ==> ~((order:complex->(complex)list->num) (a:complex)
              (p:(complex)list) =
              0) [22]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:complex list") SUBST_ALL_TAC)),6,10,11;
        (p:(complex)list) = [] \/
        (?(q:(complex)list).
             (p:(complex)list) =
             (poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
             (q:(complex)list))
        ==> ~((order:complex->(complex)list->num) (a:complex)
              (p:(complex)list) =
              0) [23]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,10,22;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),6,10,23;
      (p:(complex)list) = [] \/
      (?(q:(complex)list).
           (p:(complex)list) =
           (poly_mul:(complex)list->(complex)list->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
           (q:(complex)list))
      ==> ~((order:complex->(complex)list->num) (a:complex)
            (p:(complex)list) =
            0) [24]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p:complex list = []")),6,7,9;
      (poly:(complex)list->complex->complex) (p:(complex)list)
      (a:complex) =
      (Cx:real->complex) ((real_of_num:num->real)0)
      ==> ~((order:complex->(complex)list->num) (a:complex)
            (p:(complex)list) =
            0) [25]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (REWRITE_RULE [POLY_LINEAR_DIVIDES]))),6,24;
      ~((order:complex->(complex)list->num) (a:complex)
        (p:(complex)list) =
        0)
      ==> (poly:(complex)list->complex->complex) (p:(complex)list)
          (a:complex) =
          (Cx:real->complex) ((real_of_num:num->real)0) [26]
      proof
        assume ~((order:complex->(complex)list->num) (a:complex)
                 (p:(complex)list) =
                 0) [27];
        ~(0 = 0)
        ==> (poly_divides:(complex)list->(complex)list->bool)
            ((poly_exp:(complex)list->num->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            0)
            (p:(complex)list) /\
            ~(poly_divides:(complex)list->(complex)list->bool)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             ((SUC:num->num) 0))
             (p:(complex)list)
        ==> (poly:(complex)list->complex->complex) (p:(complex)list)
            (a:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0) [28]
          by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [poly_exp; NOT_SUC]),6;
        !(n:num).
            (~((n:num) = 0)
             ==> (poly_divides:(complex)list->(complex)list->bool)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 (n:num))
                 (p:(complex)list) /\
                 ~(poly_divides:(complex)list->(complex)list->bool)
                  ((poly_exp:(complex)list->num->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((SUC:num->num) (n:num)))
                  (p:(complex)list)
             ==> (poly:(complex)list->complex->complex)
                 (p:(complex)list)
                 (a:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
            ==> ~((SUC:num->num) (n:num) = 0)
            ==> (poly_divides:(complex)list->(complex)list->bool)
                ((poly_exp:(complex)list->num->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                ((SUC:num->num) (n:num)))
                (p:(complex)list) /\
                ~(poly_divides:(complex)list->(complex)list->bool)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 ((SUC:num->num) ((SUC:num->num) (n:num))))
                 (p:(complex)list)
            ==> (poly:(complex)list->complex->complex)
                (p:(complex)list)
                (a:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0) [29]
        proof
          let n be num;
          assume ~((n:num) = 0)
                 ==> (poly_divides:(complex)list->(complex)list->bool)
                     ((poly_exp:(complex)list->num->(complex)list)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                     (n:num))
                     (p:(complex)list) /\
                     ~(poly_divides:(complex)list->(complex)list->bool)
                      ((poly_exp:(complex)list->num->(complex)list)
                       [(complex_neg:complex->complex) (a:complex);
                        (Cx:real->complex) ((real_of_num:num->real)1)]
                      ((SUC:num->num) (n:num)))
                      (p:(complex)list)
                 ==> (poly:(complex)list->complex->complex)
                     (p:(complex)list)
                     (a:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0) [30];
          !(s:(complex)list).
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               (n:num)))
              (s:(complex)list))
              (a:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0) [31]
          proof
            let s be (complex)list;
            (complex_mul:complex->complex->complex)
            ((complex_mul:complex->complex->complex)
             ((complex_add:complex->complex->complex)
              ((complex_neg:complex->complex) (a:complex))
             ((complex_mul:complex->complex->complex) (a:complex)
             ((complex_add:complex->complex->complex)
              ((Cx:real->complex) ((real_of_num:num->real)1))
             ((complex_mul:complex->complex->complex) (a:complex)
             ((Cx:real->complex) ((real_of_num:num->real)0))))))
            ((poly:(complex)list->complex->complex)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (n:num))
            (a:complex)))
            ((poly:(complex)list->complex->complex) (s:(complex)list)
            (a:complex)) =
            (Cx:real->complex) ((real_of_num:num->real)0) [32]
              by MIZ3_HOL_CONTEXT [""; ""] (SIMPLE_COMPLEX_ARITH_TAC),6,30;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [POLY_MUL; poly]),6,30,32;
          (?(q:(complex)list).
               (poly:(complex)list->complex->complex) (p:(complex)list) =
               (poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                ((poly_exp:(complex)list->num->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                (n:num)))
               (q:(complex)list)))
          ==> (poly:(complex)list->complex->complex) (p:(complex)list)
              (a:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0) [33]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:complex list") SUBST1_TAC)),6,30,31;
          (poly_divides:(complex)list->(complex)list->bool)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          ((poly_exp:(complex)list->num->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          (n:num)))
          (p:(complex)list)
          ==> (poly:(complex)list->complex->complex) (p:(complex)list)
              (a:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0) [34]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [divides]),6,30,33;
          (poly_divides:(complex)list->(complex)list->bool)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          ((poly_exp:(complex)list->num->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          (n:num)))
          (p:(complex)list) /\
          ~(poly_divides:(complex)list->(complex)list->bool)
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
           ((poly_exp:(complex)list->num->(complex)list)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
           (n:num))))
           (p:(complex)list)
          ==> (poly:(complex)list->complex->complex) (p:(complex)list)
              (a:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0) [35]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT1)),6,30,34;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [poly_exp; NOT_SUC]),6,30,35;
        !(n:num).
            ~((n:num) = 0)
            ==> (poly_divides:(complex)list->(complex)list->bool)
                ((poly_exp:(complex)list->num->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                (n:num))
                (p:(complex)list) /\
                ~(poly_divides:(complex)list->(complex)list->bool)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 ((SUC:num->num) (n:num)))
                 (p:(complex)list)
            ==> (poly:(complex)list->complex->complex)
                (p:(complex)list)
                (a:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0) [36]
          by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),6,28,29;
        ~((order:complex->(complex)list->num) (a:complex)
          (p:(complex)list) =
          0)
        ==> (poly_divides:(complex)list->(complex)list->bool)
            ((poly_exp:(complex)list->num->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            ((order:complex->(complex)list->num) (a:complex)
            (p:(complex)list)))
            (p:(complex)list) /\
            ~(poly_divides:(complex)list->(complex)list->bool)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             ((SUC:num->num)
             ((order:complex->(complex)list->num) (a:complex)
             (p:(complex)list))))
             (p:(complex)list)
        ==> (poly:(complex)list->complex->complex) (p:(complex)list)
            (a:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0) [37]
          by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "order a p"), (parse_term "n:num"))),6,36;
        (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        ((order:complex->(complex)list->num) (a:complex)
        (p:(complex)list)))
        (p:(complex)list) /\
        ~(poly_divides:(complex)list->(complex)list->bool)
         ((poly_exp:(complex)list->num->(complex)list)
          [(complex_neg:complex->complex) (a:complex);
           (Cx:real->complex) ((real_of_num:num->real)1)]
         ((SUC:num->num)
         ((order:complex->(complex)list->num) (a:complex)
         (p:(complex)list))))
         (p:(complex)list)
        ==> (poly:(complex)list->complex->complex) (p:(complex)list)
            (a:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0) [38]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~(order a p = 0)")),6,27,37;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "a:complex"))) (MATCH_MP ORDER_THM))),6,27,38;
      ((poly:(complex)list->complex->complex) (p:(complex)list)
       (a:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)) =
      ~((order:complex->(complex)list->num) (a:complex)
        (p:(complex)list) =
        0) [39] by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),6,25,26;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [poly]),6,39;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "poly p = poly []")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let ORDER_DIVIDES = Miz3_inline.prove
 (`!p a n. ([--a; Cx(&1)] exp n) divides p <=>
           (poly p = poly []) \/ n <= order a p`,
  ("@binding:Complex/cpoly.ml:611:4:ORDER_DIVIDES:0", {miz|!(p:(complex)list) (a:complex) (n:num).
    (poly_divides:(complex)list->(complex)list->bool)
    ((poly_exp:(complex)list->num->(complex)list)
     [(complex_neg:complex->complex) (a:complex);
      (Cx:real->complex) ((real_of_num:num->real)1)]
    (n:num))
    (p:(complex)list) =
    ((poly:(complex)list->complex->complex) (p:(complex)list) =
     (poly:(complex)list->complex->complex) [] \/
     (n:num) <=
     (order:complex->(complex)list->num) (a:complex) (p:(complex)list)) [1]
proof
  !(n:num) (a:complex) (p:(complex)list).
      (poly_divides:(complex)list->(complex)list->bool)
      ((poly_exp:(complex)list->num->(complex)list)
       [(complex_neg:complex->complex) (a:complex);
        (Cx:real->complex) ((real_of_num:num->real)1)]
      (n:num))
      (p:(complex)list) =
      ((poly:(complex)list->complex->complex) (p:(complex)list) =
       (poly:(complex)list->complex->complex) [] \/
       (n:num) <=
       (order:complex->(complex)list->num) (a:complex)
       (p:(complex)list)) [2]
  proof
    let n be num;
    let a be complex;
    let p be (complex)list;
    (poly:(complex)list->complex->complex) (p:(complex)list) =
    (poly:(complex)list->complex->complex) []
    ==> (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        (n:num))
        (p:(complex)list) =
        ((poly:(complex)list->complex->complex) (p:(complex)list) =
         (poly:(complex)list->complex->complex) [] \/
         (n:num) <=
         (order:complex->(complex)list->num) (a:complex)
         (p:(complex)list)) [3]
    proof
      assume (poly:(complex)list->complex->complex) (p:(complex)list) =
             (poly:(complex)list->complex->complex) [] [4];
      (poly:(complex)list->complex->complex) [] =
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       ((poly_exp:(complex)list->num->(complex)list)
        [(complex_neg:complex->complex) (a:complex);
         (Cx:real->complex) ((real_of_num:num->real)1)]
       (n:num))
      []) [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; poly; COMPLEX_MUL_RZERO]),4;
      ?(q:(complex)list).
          (poly:(complex)list->complex->complex) [] =
          (poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           ((poly_exp:(complex)list->num->(complex)list)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
           (n:num))
          (q:(complex)list)) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "[]:complex list")),4,5;
      (poly_divides:(complex)list->(complex)list->bool)
      ((poly_exp:(complex)list->num->(complex)list)
       [(complex_neg:complex->complex) (a:complex);
        (Cx:real->complex) ((real_of_num:num->real)1)]
      (n:num))
      (p:(complex)list) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [divides]),4,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,7;
    ~((poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) [])
    ==> (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        (n:num))
        (p:(complex)list) =
        ((poly:(complex)list->complex->complex) (p:(complex)list) =
         (poly:(complex)list->complex->complex) [] \/
         (n:num) <=
         (order:complex->(complex)list->num) (a:complex)
         (p:(complex)list)) [8]
    proof
      assume ~((poly:(complex)list->complex->complex) (p:(complex)list) =
               (poly:(complex)list->complex->complex) []) [9];
      (poly_divides:(complex)list->(complex)list->bool)
      ((poly_exp:(complex)list->num->(complex)list)
       [(complex_neg:complex->complex) (a:complex);
        (Cx:real->complex) ((real_of_num:num->real)1)]
      (n:num))
      (p:(complex)list) =
      ((n:num) <=
       (order:complex->(complex)list->num) (a:complex)
       (p:(complex)list)) [10]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [ORDER_THM; POLY_EXP_DIVIDES; NOT_LE; LE_SUC_LT]),9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),9,10;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "poly p = poly []")),3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let ORDER_DECOMP = Miz3_inline.prove
 (`!p a. ~(poly p = poly [])
         ==> ?q. (poly p = poly (([--a; Cx(&1)] exp (order a p)) ** q)) /\
                 ~([--a; Cx(&1)] divides q)`,
  ("@binding:Complex/cpoly.ml:620:4:ORDER_DECOMP:0", {miz|!(p:(complex)list) (a:complex).
    ~((poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) [])
    ==> (?(q:(complex)list).
             (poly:(complex)list->complex->complex) (p:(complex)list) =
             (poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              ((poly_exp:(complex)list->num->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              ((order:complex->(complex)list->num) (a:complex)
              (p:(complex)list)))
             (q:(complex)list)) /\
             ~(poly_divides:(complex)list->(complex)list->bool)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
              (q:(complex)list)) [1]
proof
  let p be (complex)list;
  let a be complex;
  assume ~((poly:(complex)list->complex->complex) (p:(complex)list) =
           (poly:(complex)list->complex->complex) []) [2];
  ~(poly_divides:(complex)list->(complex)list->bool)
   ((poly_exp:(complex)list->num->(complex)list)
    [(complex_neg:complex->complex) (a:complex);
     (Cx:real->complex) ((real_of_num:num->real)1)]
   ((SUC:num->num)
   ((order:complex->(complex)list->num) (a:complex) (p:(complex)list))))
   (p:(complex)list)
  ==> (poly_divides:(complex)list->(complex)list->bool)
      ((poly_exp:(complex)list->num->(complex)list)
       [(complex_neg:complex->complex) (a:complex);
        (Cx:real->complex) ((real_of_num:num->real)1)]
      ((order:complex->(complex)list->num) (a:complex)
      (p:(complex)list)))
      (p:(complex)list)
  ==> (?(q:(complex)list).
           (poly:(complex)list->complex->complex) (p:(complex)list) =
           (poly:(complex)list->complex->complex)
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            ((poly_exp:(complex)list->num->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            ((order:complex->(complex)list->num) (a:complex)
            (p:(complex)list)))
           (q:(complex)list)) /\
           ~(poly_divides:(complex)list->(complex)list->bool)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
            (q:(complex)list)) [3]
  proof
    assume ~(poly_divides:(complex)list->(complex)list->bool)
            ((poly_exp:(complex)list->num->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            ((SUC:num->num)
            ((order:complex->(complex)list->num) (a:complex)
            (p:(complex)list))))
            (p:(complex)list) [4];
    !(q:(complex)list).
        (poly:(complex)list->complex->complex) (p:(complex)list) =
        (poly:(complex)list->complex->complex)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         ((poly_exp:(complex)list->num->(complex)list)
          [(complex_neg:complex->complex) (a:complex);
           (Cx:real->complex) ((real_of_num:num->real)1)]
         ((order:complex->(complex)list->num) (a:complex)
         (p:(complex)list)))
        (q:(complex)list))
        ==> (?(q:(complex)list).
                 (poly:(complex)list->complex->complex)
                 (p:(complex)list) =
                 (poly:(complex)list->complex->complex)
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  ((poly_exp:(complex)list->num->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((order:complex->(complex)list->num) (a:complex)
                  (p:(complex)list)))
                 (q:(complex)list)) /\
                 ~(poly_divides:(complex)list->(complex)list->bool)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                  (q:(complex)list)) [5]
    proof
      let q be (complex)list;
      assume (poly:(complex)list->complex->complex) (p:(complex)list) =
             (poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
             ((poly_exp:(complex)list->num->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
             ((order:complex->(complex)list->num) (a:complex)
             (p:(complex)list)))
             (q:(complex)list)) [6];
      !(r:(complex)list).
          (poly:(complex)list->complex->complex) (q:(complex)list) =
          (poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          (r:(complex)list))
          ==> (F:bool) [7]
      proof
        let r be (complex)list;
        assume (poly:(complex)list->complex->complex) (q:(complex)list) =
               (poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               (r:(complex)list)) [8];
        !(x:complex).
            (complex_mul:complex->complex->complex)
            ((poly:(complex)list->complex->complex)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             ((order:complex->(complex)list->num) (a:complex)
             (p:(complex)list)))
            (x:complex))
            ((complex_mul:complex->complex->complex)
             ((poly:(complex)list->complex->complex)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (x:complex))
            ((poly:(complex)list->complex->complex) (r:(complex)list)
            (x:complex))) =
            (complex_mul:complex->complex->complex)
            ((complex_mul:complex->complex->complex)
             ((poly:(complex)list->complex->complex)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (x:complex))
            ((poly:(complex)list->complex->complex)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             ((order:complex->(complex)list->num) (a:complex)
             (p:(complex)list)))
            (x:complex)))
            ((poly:(complex)list->complex->complex) (r:(complex)list)
            (x:complex)) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMPLE_COMPLEX_ARITH_TAC),2,6,8;
        (poly:(complex)list->complex->complex) (p:(complex)list) =
        (poly:(complex)list->complex->complex)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         ((poly_exp:(complex)list->num->(complex)list)
          [(complex_neg:complex->complex) (a:complex);
           (Cx:real->complex) ((real_of_num:num->real)1)]
         ((SUC:num->num)
         ((order:complex->(complex)list->num) (a:complex)
         (p:(complex)list))))
        (r:(complex)list)) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [POLY_MUL; FUN_EQ_THM; poly_exp]),2,6,8,9;
        ?(q:(complex)list).
            (poly:(complex)list->complex->complex) (p:(complex)list) =
            (poly:(complex)list->complex->complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             ((SUC:num->num)
             ((order:complex->(complex)list->num) (a:complex)
             (p:(complex)list))))
            (q:(complex)list)) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "r:complex list")),2,6,8,10;
        (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        ((SUC:num->num)
        ((order:complex->(complex)list->num) (a:complex)
        (p:(complex)list))))
        (p:(complex)list) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [divides]),2,6,8,11;
        ~(poly_divides:(complex)list->(complex)list->bool)
         ((poly_exp:(complex)list->num->(complex)list)
          [(complex_neg:complex->complex) (a:complex);
           (Cx:real->complex) ((real_of_num:num->real)1)]
         ((SUC:num->num)
         ((order:complex->(complex)list->num) (a:complex)
         (p:(complex)list))))
         (p:(complex)list)
        ==> (F:bool) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,8,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "~(poly_divides:(complex)list->(complex)list->bool)\n ((poly_exp:(complex)list->num->(complex)list)\n  [(complex_neg:complex->complex) (a:complex);\n   (Cx:real->complex) ((real_of_num:num->real)1)]\n ((SUC:num->num)\n ((order:complex->(complex)list->num) (a:complex) (p:(complex)list))))\n (p:(complex)list)")),2,4,6,8,13;
      ~(poly_divides:(complex)list->(complex)list->bool)
       [(complex_neg:complex->complex) (a:complex);
        (Cx:real->complex) ((real_of_num:num->real)1)]
       (q:(complex)list) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_TAC (parse_term "r: complex list")) (REWRITE_RULE [divides]))),2,4,6,7;
      (poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       ((poly_exp:(complex)list->num->(complex)list)
        [(complex_neg:complex->complex) (a:complex);
         (Cx:real->complex) ((real_of_num:num->real)1)]
       ((order:complex->(complex)list->num) (a:complex)
       (p:(complex)list)))
      (q:(complex)list)) /\
      ~(poly_divides:(complex)list->(complex)list->bool)
       [(complex_neg:complex->complex) (a:complex);
        (Cx:real->complex) ((real_of_num:num->real)1)]
       (q:(complex)list) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),2,4,6,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "q:complex list")),2,4,6,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_TAC (parse_term "q:complex list")) (REWRITE_RULE [divides]))),2,4,5;
  (!(a:complex).
       (poly_divides:(complex)list->(complex)list->bool)
       ((poly_exp:(complex)list->num->(complex)list)
        [(complex_neg:complex->complex) (a:complex);
         (Cx:real->complex) ((real_of_num:num->real)1)]
       ((order:complex->(complex)list->num) (a:complex)
       (p:(complex)list)))
       (p:(complex)list) /\
       ~(poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        ((SUC:num->num)
        ((order:complex->(complex)list->num) (a:complex)
        (p:(complex)list))))
        (p:(complex)list))
  ==> (?(q:(complex)list).
           (poly:(complex)list->complex->complex) (p:(complex)list) =
           (poly:(complex)list->complex->complex)
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            ((poly_exp:(complex)list->num->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            ((order:complex->(complex)list->num) (a:complex)
            (p:(complex)list)))
           (q:(complex)list)) /\
           ~(poly_divides:(complex)list->(complex)list->bool)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
            (q:(complex)list)) [16]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o) (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) (SPEC (parse_term "a:complex")))),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP ORDER_THM))),2,16;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Important composition properties of orders.                               *)
(* ------------------------------------------------------------------------- *)

let ORDER_MUL = Miz3_inline.prove
 (`!a p q. ~(poly (p ** q) = poly []) ==>
           (order a (p ** q) = order a p + order a q)`,
  ("@binding:Complex/cpoly.ml:639:4:ORDER_MUL:0", {miz|!(a:complex) (p:(complex)list) (q:(complex)list).
    ~((poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       (p:(complex)list)
      (q:(complex)list)) =
      (poly:(complex)list->complex->complex) [])
    ==> (order:complex->(complex)list->num) (a:complex)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (p:(complex)list)
        (q:(complex)list)) =
        (order:complex->(complex)list->num) (a:complex)
        (p:(complex)list) +
        (order:complex->(complex)list->num) (a:complex)
        (q:(complex)list) [1]
proof
  !(p:(complex)list) (q:(complex)list) (a:complex).
      ~((poly:(complex)list->complex->complex)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (p:(complex)list)
        (q:(complex)list)) =
        (poly:(complex)list->complex->complex) [])
      ==> (order:complex->(complex)list->num) (a:complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
          (q:(complex)list)) =
          (order:complex->(complex)list->num) (a:complex)
          (p:(complex)list) +
          (order:complex->(complex)list->num) (a:complex)
          (q:(complex)list) [2]
  proof
    let p q be (complex)list;
    let a be complex;
    ~((poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       (p:(complex)list)
      (q:(complex)list)) =
      (poly:(complex)list->complex->complex) [])
    ==> ~((poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
          (q:(complex)list)) =
          (poly:(complex)list->complex->complex) [])
    ==> (order:complex->(complex)list->num) (a:complex)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (p:(complex)list)
        (q:(complex)list)) =
        (order:complex->(complex)list->num) (a:complex)
        (p:(complex)list) +
        (order:complex->(complex)list->num) (a:complex)
        (q:(complex)list) [3]
    proof
      assume ~((poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                (p:(complex)list)
               (q:(complex)list)) =
               (poly:(complex)list->complex->complex) []) [4];
      ~((poly:(complex)list->complex->complex) (q:(complex)list) =
        (poly:(complex)list->complex->complex) [])
      ==> ~((poly:(complex)list->complex->complex) (p:(complex)list) =
            (poly:(complex)list->complex->complex) [])
      ==> (order:complex->(complex)list->num) (a:complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
          (q:(complex)list)) =
          (order:complex->(complex)list->num) (a:complex)
          (p:(complex)list) +
          (order:complex->(complex)list->num) (a:complex)
          (q:(complex)list) [5]
      proof
        assume ~((poly:(complex)list->complex->complex)
                 (q:(complex)list) =
                 (poly:(complex)list->complex->complex) []) [6];
        assume ~((poly:(complex)list->complex->complex)
                 (p:(complex)list) =
                 (poly:(complex)list->complex->complex) []) [7];
        !(r:(complex)list).
            (poly:(complex)list->complex->complex) (p:(complex)list) =
            (poly:(complex)list->complex->complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             ((poly_exp:(complex)list->num->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             ((order:complex->(complex)list->num) (a:complex)
             (p:(complex)list)))
            (r:(complex)list))
            ==> (poly_divides:(complex)list->(complex)list->bool)
                ((poly_exp:(complex)list->num->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                ((order:complex->(complex)list->num) (a:complex)
                 (p:(complex)list) +
                 (order:complex->(complex)list->num) (a:complex)
                 (q:(complex)list)))
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (p:(complex)list)
                (q:(complex)list)) [8]
        proof
          let r be (complex)list;
          assume (poly:(complex)list->complex->complex)
                 (p:(complex)list) =
                 (poly:(complex)list->complex->complex)
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  ((poly_exp:(complex)list->num->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((order:complex->(complex)list->num) (a:complex)
                  (p:(complex)list)))
                 (r:(complex)list)) [9];
          !(s:(complex)list).
              (poly:(complex)list->complex->complex) (q:(complex)list) =
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               ((order:complex->(complex)list->num) (a:complex)
               (q:(complex)list)))
              (s:(complex)list))
              ==> (poly_divides:(complex)list->(complex)list->bool)
                  ((poly_exp:(complex)list->num->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((order:complex->(complex)list->num) (a:complex)
                   (p:(complex)list) +
                   (order:complex->(complex)list->num) (a:complex)
                   (q:(complex)list)))
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (p:(complex)list)
                  (q:(complex)list)) [10]
          proof
            let s be (complex)list;
            assume (poly:(complex)list->complex->complex)
                   (q:(complex)list) =
                   (poly:(complex)list->complex->complex)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                   ((poly_exp:(complex)list->num->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                   ((order:complex->(complex)list->num) (a:complex)
                   (q:(complex)list)))
                   (s:(complex)list)) [11];
            !(x:complex).
                (complex_mul:complex->complex->complex)
                ((complex_mul:complex->complex->complex)
                 ((poly:(complex)list->complex->complex)
                  ((poly_exp:(complex)list->num->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((order:complex->(complex)list->num) (a:complex)
                  (p:(complex)list)))
                 (x:complex))
                ((poly:(complex)list->complex->complex)
                 (r:(complex)list)
                (x:complex)))
                ((complex_mul:complex->complex->complex)
                 ((poly:(complex)list->complex->complex)
                  ((poly_exp:(complex)list->num->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((order:complex->(complex)list->num) (a:complex)
                  (q:(complex)list)))
                 (x:complex))
                ((poly:(complex)list->complex->complex)
                 (s:(complex)list)
                (x:complex))) =
                (complex_mul:complex->complex->complex)
                ((complex_mul:complex->complex->complex)
                 ((poly:(complex)list->complex->complex)
                  ((poly_exp:(complex)list->num->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((order:complex->(complex)list->num) (a:complex)
                  (p:(complex)list)))
                 (x:complex))
                ((poly:(complex)list->complex->complex)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 ((order:complex->(complex)list->num) (a:complex)
                 (q:(complex)list)))
                (x:complex)))
                ((complex_mul:complex->complex->complex)
                 ((poly:(complex)list->complex->complex)
                  (s:(complex)list)
                 (x:complex))
                ((poly:(complex)list->complex->complex)
                 (r:(complex)list)
                (x:complex))) [12]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SIMPLE_COMPLEX_ARITH_TAC),4,7,6,9,11;
            !(x:complex).
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (p:(complex)list)
                (q:(complex)list))
                (x:complex) =
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 ((order:complex->(complex)list->num) (a:complex)
                  (p:(complex)list) +
                  (order:complex->(complex)list->num) (a:complex)
                  (q:(complex)list)))
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (s:(complex)list)
                (r:(complex)list)))
                (x:complex) [13]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [POLY_MUL; POLY_EXP_ADD]),4,7,6,9,11,12;
            ?(q':(complex)list).
                !(x:complex).
                    (poly:(complex)list->complex->complex)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     (p:(complex)list)
                    (q:(complex)list))
                    (x:complex) =
                    (poly:(complex)list->complex->complex)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     ((poly_exp:(complex)list->num->(complex)list)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                     ((order:complex->(complex)list->num) (a:complex)
                      (p:(complex)list) +
                      (order:complex->(complex)list->num) (a:complex)
                      (q:(complex)list)))
                    (q':(complex)list))
                    (x:complex) [14]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(poly_mul:(complex)list->(complex)list->(complex)list) (s:(complex)list)\n(r:(complex)list)")),4,7,6,9,11,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides; FUN_EQ_THM]),4,7,6,9,11,14;
          (poly_divides:(complex)list->(complex)list->bool)
          ((poly_exp:(complex)list->num->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          ((order:complex->(complex)list->num) (a:complex)
          (q:(complex)list)))
          (q:(complex)list)
          ==> (poly_divides:(complex)list->(complex)list->bool)
              ((poly_exp:(complex)list->num->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              ((order:complex->(complex)list->num) (a:complex)
               (p:(complex)list) +
               (order:complex->(complex)list->num) (a:complex)
               (q:(complex)list)))
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (p:(complex)list)
              (q:(complex)list)) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_TAC (parse_term "s: complex list")) (REWRITE_RULE [divides]))),4,7,6,9,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (CONJUNCT1
     (SPEC (parse_term "a:complex")
        (MATCH_MP ORDER_THM (ASSUME (parse_term "~(poly q = poly [])")))))),4,7,6,9,15;
        (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        ((order:complex->(complex)list->num) (a:complex)
        (p:(complex)list)))
        (p:(complex)list)
        ==> (poly_divides:(complex)list->(complex)list->bool)
            ((poly_exp:(complex)list->num->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            ((order:complex->(complex)list->num) (a:complex)
             (p:(complex)list) +
             (order:complex->(complex)list->num) (a:complex)
             (q:(complex)list)))
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             (p:(complex)list)
            (q:(complex)list)) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_TAC (parse_term "r: complex list")) (REWRITE_RULE [divides]))),4,7,6,8;
        (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        ((order:complex->(complex)list->num) (a:complex)
         (p:(complex)list) +
         (order:complex->(complex)list->num) (a:complex)
         (q:(complex)list)))
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (p:(complex)list)
        (q:(complex)list)) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (CONJUNCT1
     (SPEC (parse_term "a:complex")
        (MATCH_MP ORDER_THM (ASSUME (parse_term "~(poly p = poly [])")))))),4,7,6,16;
        !(r:(complex)list).
            ~(poly_divides:(complex)list->(complex)list->bool)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
             (r:(complex)list)
            ==> (poly:(complex)list->complex->complex)
                (p:(complex)list) =
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 ((order:complex->(complex)list->num) (a:complex)
                 (p:(complex)list)))
                (r:(complex)list))
            ==> ~(poly_divides:(complex)list->(complex)list->bool)
                 ((poly_exp:(complex)list->num->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 ((SUC:num->num)
                 ((order:complex->(complex)list->num) (a:complex)
                  (p:(complex)list) +
                  (order:complex->(complex)list->num) (a:complex)
                  (q:(complex)list))))
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  (p:(complex)list)
                 (q:(complex)list)) [18]
        proof
          let r be (complex)list;
          assume ~(poly_divides:(complex)list->(complex)list->bool)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                  (r:(complex)list) [19];
          assume (poly:(complex)list->complex->complex)
                 (p:(complex)list) =
                 (poly:(complex)list->complex->complex)
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  ((poly_exp:(complex)list->num->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((order:complex->(complex)list->num) (a:complex)
                  (p:(complex)list)))
                 (r:(complex)list)) [20];
          !(s:(complex)list).
              ~(poly_divides:(complex)list->(complex)list->bool)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
               (s:(complex)list)
              ==> (poly:(complex)list->complex->complex)
                  (q:(complex)list) =
                  (poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   ((poly_exp:(complex)list->num->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   ((order:complex->(complex)list->num) (a:complex)
                   (q:(complex)list)))
                  (s:(complex)list))
              ==> ~(poly_divides:(complex)list->(complex)list->bool)
                   ((poly_exp:(complex)list->num->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   ((SUC:num->num)
                   ((order:complex->(complex)list->num) (a:complex)
                    (p:(complex)list) +
                    (order:complex->(complex)list->num) (a:complex)
                    (q:(complex)list))))
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (p:(complex)list)
                   (q:(complex)list)) [21]
          proof
            let s be (complex)list;
            assume ~(poly_divides:(complex)list->(complex)list->bool)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                    (s:(complex)list) [22];
            assume (poly:(complex)list->complex->complex)
                   (q:(complex)list) =
                   (poly:(complex)list->complex->complex)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                   ((poly_exp:(complex)list->num->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                   ((order:complex->(complex)list->num) (a:complex)
                   (q:(complex)list)))
                   (s:(complex)list)) [23];
            !(t:(complex)list).
                (!(x:complex).
                     (complex_mul:complex->complex->complex)
                     ((complex_mul:complex->complex->complex)
                      ((poly:(complex)list->complex->complex)
                       ((poly_exp:(complex)list->num->(complex)list)
                        [(complex_neg:complex->complex) (a:complex);
                         (Cx:real->complex) ((real_of_num:num->real)1)]
                       ((order:complex->(complex)list->num) (a:complex)
                       (p:(complex)list)))
                      (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (r:(complex)list)
                     (x:complex)))
                     ((complex_mul:complex->complex->complex)
                      ((poly:(complex)list->complex->complex)
                       ((poly_exp:(complex)list->num->(complex)list)
                        [(complex_neg:complex->complex) (a:complex);
                         (Cx:real->complex) ((real_of_num:num->real)1)]
                       ((order:complex->(complex)list->num) (a:complex)
                       (q:(complex)list)))
                      (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (s:(complex)list)
                     (x:complex))) =
                     (complex_mul:complex->complex->complex)
                     ((complex_mul:complex->complex->complex)
                      ((poly:(complex)list->complex->complex)
                       [(complex_neg:complex->complex) (a:complex);
                        (Cx:real->complex) ((real_of_num:num->real)1)]
                      (x:complex))
                     ((complex_mul:complex->complex->complex)
                      ((poly:(complex)list->complex->complex)
                       ((poly_exp:(complex)list->num->(complex)list)
                        [(complex_neg:complex->complex) (a:complex);
                         (Cx:real->complex) ((real_of_num:num->real)1)]
                       ((order:complex->(complex)list->num) (a:complex)
                       (p:(complex)list)))
                      (x:complex))
                     ((poly:(complex)list->complex->complex)
                      ((poly_exp:(complex)list->num->(complex)list)
                       [(complex_neg:complex->complex) (a:complex);
                        (Cx:real->complex) ((real_of_num:num->real)1)]
                      ((order:complex->(complex)list->num) (a:complex)
                      (q:(complex)list)))
                     (x:complex))))
                     ((poly:(complex)list->complex->complex)
                      (t:(complex)list)
                     (x:complex)))
                ==> (F:bool) [24]
            proof
              let t be (complex)list;
              assume !(x:complex).
                         (complex_mul:complex->complex->complex)
                         ((complex_mul:complex->complex->complex)
                          ((poly:(complex)list->complex->complex)
                           ((poly_exp:(complex)list->num->(complex)list)
                            [(complex_neg:complex->complex) (a:complex);
                             (Cx:real->complex)
                             ((real_of_num:num->real)1)]
                           ((order:complex->(complex)list->num)
                            (a:complex)
                           (p:(complex)list)))
                          (x:complex))
                         ((poly:(complex)list->complex->complex)
                          (r:(complex)list)
                         (x:complex)))
                         ((complex_mul:complex->complex->complex)
                          ((poly:(complex)list->complex->complex)
                           ((poly_exp:(complex)list->num->(complex)list)
                            [(complex_neg:complex->complex) (a:complex);
                             (Cx:real->complex)
                             ((real_of_num:num->real)1)]
                           ((order:complex->(complex)list->num)
                            (a:complex)
                           (q:(complex)list)))
                          (x:complex))
                         ((poly:(complex)list->complex->complex)
                          (s:(complex)list)
                         (x:complex))) =
                         (complex_mul:complex->complex->complex)
                         ((complex_mul:complex->complex->complex)
                          ((poly:(complex)list->complex->complex)
                           [(complex_neg:complex->complex) (a:complex);
                            (Cx:real->complex)
                            ((real_of_num:num->real)1)]
                          (x:complex))
                         ((complex_mul:complex->complex->complex)
                          ((poly:(complex)list->complex->complex)
                           ((poly_exp:(complex)list->num->(complex)list)
                            [(complex_neg:complex->complex) (a:complex);
                             (Cx:real->complex)
                             ((real_of_num:num->real)1)]
                           ((order:complex->(complex)list->num)
                            (a:complex)
                           (p:(complex)list)))
                          (x:complex))
                         ((poly:(complex)list->complex->complex)
                          ((poly_exp:(complex)list->num->(complex)list)
                           [(complex_neg:complex->complex) (a:complex);
                            (Cx:real->complex)
                            ((real_of_num:num->real)1)]
                          ((order:complex->(complex)list->num)
                           (a:complex)
                          (q:(complex)list)))
                         (x:complex))))
                         ((poly:(complex)list->complex->complex)
                          (t:(complex)list)
                         (x:complex)) [25];
              (!(x:complex).
                   (complex_mul:complex->complex->complex)
                   ((complex_mul:complex->complex->complex)
                    ((poly:(complex)list->complex->complex)
                     ((poly_exp:(complex)list->num->(complex)list)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                     ((order:complex->(complex)list->num) (a:complex)
                     (p:(complex)list)))
                    (x:complex))
                   ((poly:(complex)list->complex->complex)
                    (r:(complex)list)
                   (x:complex)))
                   ((complex_mul:complex->complex->complex)
                    ((poly:(complex)list->complex->complex)
                     ((poly_exp:(complex)list->num->(complex)list)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                     ((order:complex->(complex)list->num) (a:complex)
                     (q:(complex)list)))
                    (x:complex))
                   ((poly:(complex)list->complex->complex)
                    (s:(complex)list)
                   (x:complex))) =
                   (complex_mul:complex->complex->complex)
                   ((complex_mul:complex->complex->complex)
                    ((poly:(complex)list->complex->complex)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    (x:complex))
                   ((complex_mul:complex->complex->complex)
                    ((poly:(complex)list->complex->complex)
                     ((poly_exp:(complex)list->num->(complex)list)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                     ((order:complex->(complex)list->num) (a:complex)
                     (p:(complex)list)))
                    (x:complex))
                   ((poly:(complex)list->complex->complex)
                    ((poly_exp:(complex)list->num->(complex)list)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    ((order:complex->(complex)list->num) (a:complex)
                    (q:(complex)list)))
                   (x:complex))))
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   (x:complex)))
              ==> (!(x:complex).
                       (complex_mul:complex->complex->complex)
                       ((poly:(complex)list->complex->complex)
                        ((poly_exp:(complex)list->num->(complex)list)
                         [(complex_neg:complex->complex) (a:complex);
                          (Cx:real->complex) ((real_of_num:num->real)1)]
                        ((order:complex->(complex)list->num)
                         (a:complex)
                        (q:(complex)list)))
                       (x:complex))
                       ((complex_mul:complex->complex->complex)
                        ((poly:(complex)list->complex->complex)
                         ((poly_exp:(complex)list->num->(complex)list)
                          [(complex_neg:complex->complex) (a:complex);
                           (Cx:real->complex)
                           ((real_of_num:num->real)1)]
                         ((order:complex->(complex)list->num)
                          (a:complex)
                         (p:(complex)list)))
                        (x:complex))
                       ((complex_mul:complex->complex->complex)
                        ((poly:(complex)list->complex->complex)
                         (r:(complex)list)
                        (x:complex))
                       ((poly:(complex)list->complex->complex)
                        (s:(complex)list)
                       (x:complex)))) =
                       (complex_mul:complex->complex->complex)
                       ((poly:(complex)list->complex->complex)
                        ((poly_exp:(complex)list->num->(complex)list)
                         [(complex_neg:complex->complex) (a:complex);
                          (Cx:real->complex) ((real_of_num:num->real)1)]
                        ((order:complex->(complex)list->num)
                         (a:complex)
                        (q:(complex)list)))
                       (x:complex))
                       ((complex_mul:complex->complex->complex)
                        ((poly:(complex)list->complex->complex)
                         ((poly_exp:(complex)list->num->(complex)list)
                          [(complex_neg:complex->complex) (a:complex);
                           (Cx:real->complex)
                           ((real_of_num:num->real)1)]
                         ((order:complex->(complex)list->num)
                          (a:complex)
                         (p:(complex)list)))
                        (x:complex))
                       ((complex_mul:complex->complex->complex)
                        ((poly:(complex)list->complex->complex)
                         [(complex_neg:complex->complex) (a:complex);
                          (Cx:real->complex) ((real_of_num:num->real)1)]
                        (x:complex))
                       ((poly:(complex)list->complex->complex)
                        (t:(complex)list)
                       (x:complex))))) [26]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [COMPLEX_MUL_AC]),4,7,6,20,19,23,22;
              !(x:complex).
                  (complex_mul:complex->complex->complex)
                  ((poly:(complex)list->complex->complex)
                   ((poly_exp:(complex)list->num->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   ((order:complex->(complex)list->num) (a:complex)
                   (q:(complex)list)))
                  (x:complex))
                  ((complex_mul:complex->complex->complex)
                   ((poly:(complex)list->complex->complex)
                    ((poly_exp:(complex)list->num->(complex)list)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    ((order:complex->(complex)list->num) (a:complex)
                    (p:(complex)list)))
                   (x:complex))
                  ((complex_mul:complex->complex->complex)
                   ((poly:(complex)list->complex->complex)
                    (r:(complex)list)
                   (x:complex))
                  ((poly:(complex)list->complex->complex)
                   (s:(complex)list)
                  (x:complex)))) =
                  (complex_mul:complex->complex->complex)
                  ((poly:(complex)list->complex->complex)
                   ((poly_exp:(complex)list->num->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   ((order:complex->(complex)list->num) (a:complex)
                   (q:(complex)list)))
                  (x:complex))
                  ((complex_mul:complex->complex->complex)
                   ((poly:(complex)list->complex->complex)
                    ((poly_exp:(complex)list->num->(complex)list)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    ((order:complex->(complex)list->num) (a:complex)
                    (p:(complex)list)))
                   (x:complex))
                  ((complex_mul:complex->complex->complex)
                   ((poly:(complex)list->complex->complex)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   (x:complex))
                  ((poly:(complex)list->complex->complex)
                   (t:(complex)list)
                  (x:complex)))) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_forall)) concl)),4,7,6,20,19,23,22,25,26;
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               ((order:complex->(complex)list->num) (a:complex)
               (q:(complex)list)))
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               ((order:complex->(complex)list->num) (a:complex)
               (p:(complex)list)))
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (r:(complex)list)
              (s:(complex)list)))) =
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               ((order:complex->(complex)list->num) (a:complex)
               (q:(complex)list)))
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               ((order:complex->(complex)list->num) (a:complex)
               (p:(complex)list)))
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              (t:(complex)list)))) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; POLY_ADD]),4,7,6,20,19,23,22,25,27;
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               ((order:complex->(complex)list->num) (a:complex)
               (q:(complex)list)))
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               ((order:complex->(complex)list->num) (a:complex)
               (p:(complex)list)))
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (r:(complex)list)
              (s:(complex)list)))) =
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               ((order:complex->(complex)list->num) (a:complex)
               (q:(complex)list)))
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               ((order:complex->(complex)list->num) (a:complex)
               (p:(complex)list)))
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              (t:(complex)list))))
              ==> (poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   ((poly_exp:(complex)list->num->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   ((order:complex->(complex)list->num) (a:complex)
                   (p:(complex)list)))
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (r:(complex)list)
                  (s:(complex)list))) =
                  (poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   ((poly_exp:(complex)list->num->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   ((order:complex->(complex)list->num) (a:complex)
                   (p:(complex)list)))
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  (t:(complex)list))) [29]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [POLY_MUL_LCANCEL; POLY_EXP_PRIME_EQ_0]),4,7,6,20,19,23,22,25;
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               ((order:complex->(complex)list->num) (a:complex)
               (p:(complex)list)))
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (r:(complex)list)
              (s:(complex)list))) =
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               ((order:complex->(complex)list->num) (a:complex)
               (p:(complex)list)))
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              (t:(complex)list))) [30] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(poly:(complex)list->complex->complex)\n((poly_mul:(complex)list->(complex)list->(complex)list)\n ((poly_exp:(complex)list->num->(complex)list)\n  [(complex_neg:complex->complex) (a:complex);\n   (Cx:real->complex) ((real_of_num:num->real)1)]\n ((order:complex->(complex)list->num) (a:complex) (q:(complex)list)))\n((poly_mul:(complex)list->(complex)list->(complex)list)\n ((poly_exp:(complex)list->num->(complex)list)\n  [(complex_neg:complex->complex) (a:complex);\n   (Cx:real->complex) ((real_of_num:num->real)1)]\n ((order:complex->(complex)list->num) (a:complex) (p:(complex)list)))\n((poly_mul:(complex)list->(complex)list->(complex)list) (r:(complex)list)\n(s:(complex)list)))) =\n(poly:(complex)list->complex->complex)\n((poly_mul:(complex)list->(complex)list->(complex)list)\n ((poly_exp:(complex)list->num->(complex)list)\n  [(complex_neg:complex->complex) (a:complex);\n   (Cx:real->complex) ((real_of_num:num->real)1)]\n ((order:complex->(complex)list->num) (a:complex) (q:(complex)list)))\n((poly_mul:(complex)list->(complex)list->(complex)list)\n ((poly_exp:(complex)list->num->(complex)list)\n  [(complex_neg:complex->complex) (a:complex);\n   (Cx:real->complex) ((real_of_num:num->real)1)]\n ((order:complex->(complex)list->num) (a:complex) (p:(complex)list)))\n((poly_mul:(complex)list->(complex)list->(complex)list)\n [(complex_neg:complex->complex) (a:complex);\n  (Cx:real->complex) ((real_of_num:num->real)1)]\n(t:(complex)list))))")
  MP_TAC),4,7,6,20,19,23,22,25,28,29;
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               ((order:complex->(complex)list->num) (a:complex)
               (p:(complex)list)))
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (r:(complex)list)
              (s:(complex)list))) =
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_exp:(complex)list->num->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               ((order:complex->(complex)list->num) (a:complex)
               (p:(complex)list)))
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              (t:(complex)list)))
              ==> (poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (r:(complex)list)
                  (s:(complex)list)) =
                  (poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  (t:(complex)list)) [31]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [POLY_MUL_LCANCEL; POLY_EXP_PRIME_EQ_0]),4,7,6,20,19,23,22,25;
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (r:(complex)list)
              (s:(complex)list)) =
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              (t:(complex)list)) [32] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(poly:(complex)list->complex->complex)\n((poly_mul:(complex)list->(complex)list->(complex)list)\n ((poly_exp:(complex)list->num->(complex)list)\n  [(complex_neg:complex->complex) (a:complex);\n   (Cx:real->complex) ((real_of_num:num->real)1)]\n ((order:complex->(complex)list->num) (a:complex) (p:(complex)list)))\n((poly_mul:(complex)list->(complex)list->(complex)list) (r:(complex)list)\n(s:(complex)list))) =\n(poly:(complex)list->complex->complex)\n((poly_mul:(complex)list->(complex)list->(complex)list)\n ((poly_exp:(complex)list->num->(complex)list)\n  [(complex_neg:complex->complex) (a:complex);\n   (Cx:real->complex) ((real_of_num:num->real)1)]\n ((order:complex->(complex)list->num) (a:complex) (p:(complex)list)))\n((poly_mul:(complex)list->(complex)list->(complex)list)\n [(complex_neg:complex->complex) (a:complex);\n  (Cx:real->complex) ((real_of_num:num->real)1)]\n(t:(complex)list)))")
  MP_TAC),4,7,6,20,19,23,22,25,30,31;
              ?(q:(complex)list).
                  (poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (r:(complex)list)
                  (s:(complex)list)) =
                  (poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  (q:(complex)list)) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "t:complex list")),4,7,6,20,19,23,22,25,32;
              (poly_divides:(complex)list->(complex)list->bool)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (r:(complex)list)
              (s:(complex)list)) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),4,7,6,20,19,23,22,25,33;
              (poly_divides:(complex)list->(complex)list->bool)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (r:(complex)list)
              (s:(complex)list))
              ==> (F:bool) [35]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [POLY_PRIMES]),4,7,6,20,19,23,22,25;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(poly_divides:(complex)list->(complex)list->bool)\n[(complex_neg:complex->complex) (a:complex);\n (Cx:real->complex) ((real_of_num:num->real)1)]\n((poly_mul:(complex)list->(complex)list->(complex)list) (r:(complex)list)\n(s:(complex)list))")
  MP_TAC),4,7,6,20,19,23,22,25,34,35;
            ~(?(q':(complex)list).
                  !(x:complex).
                      (complex_mul:complex->complex->complex)
                      ((complex_mul:complex->complex->complex)
                       ((poly:(complex)list->complex->complex)
                        ((poly_exp:(complex)list->num->(complex)list)
                         [(complex_neg:complex->complex) (a:complex);
                          (Cx:real->complex) ((real_of_num:num->real)1)]
                        ((order:complex->(complex)list->num)
                         (a:complex)
                        (p:(complex)list)))
                       (x:complex))
                      ((poly:(complex)list->complex->complex)
                       (r:(complex)list)
                      (x:complex)))
                      ((complex_mul:complex->complex->complex)
                       ((poly:(complex)list->complex->complex)
                        ((poly_exp:(complex)list->num->(complex)list)
                         [(complex_neg:complex->complex) (a:complex);
                          (Cx:real->complex) ((real_of_num:num->real)1)]
                        ((order:complex->(complex)list->num)
                         (a:complex)
                        (q:(complex)list)))
                       (x:complex))
                      ((poly:(complex)list->complex->complex)
                       (s:(complex)list)
                      (x:complex))) =
                      (complex_mul:complex->complex->complex)
                      ((complex_mul:complex->complex->complex)
                       ((poly:(complex)list->complex->complex)
                        [(complex_neg:complex->complex) (a:complex);
                         (Cx:real->complex) ((real_of_num:num->real)1)]
                       (x:complex))
                      ((complex_mul:complex->complex->complex)
                       ((poly:(complex)list->complex->complex)
                        ((poly_exp:(complex)list->num->(complex)list)
                         [(complex_neg:complex->complex) (a:complex);
                          (Cx:real->complex) ((real_of_num:num->real)1)]
                        ((order:complex->(complex)list->num)
                         (a:complex)
                        (p:(complex)list)))
                       (x:complex))
                      ((poly:(complex)list->complex->complex)
                       ((poly_exp:(complex)list->num->(complex)list)
                        [(complex_neg:complex->complex) (a:complex);
                         (Cx:real->complex) ((real_of_num:num->real)1)]
                       ((order:complex->(complex)list->num) (a:complex)
                       (q:(complex)list)))
                      (x:complex))))
                      ((poly:(complex)list->complex->complex)
                       (q':(complex)list)
                      (x:complex))) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:complex list") STRIP_ASSUME_TAC)),4,7,6,20,19,23,22,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [divides; FUN_EQ_THM; POLY_EXP_ADD; POLY_MUL; poly_exp]),4,7,6,20,19,23,22,36;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_CHOOSE_THEN (parse_term "s: complex list") STRIP_ASSUME_TAC
  (SPEC (parse_term "a:complex")
     (MATCH_MP ORDER_DECOMP (ASSUME (parse_term "~(poly q = poly [])"))))),4,7,6,20,19,21;
        ~(poly_divides:(complex)list->(complex)list->bool)
         ((poly_exp:(complex)list->num->(complex)list)
          [(complex_neg:complex->complex) (a:complex);
           (Cx:real->complex) ((real_of_num:num->real)1)]
         ((SUC:num->num)
         ((order:complex->(complex)list->num) (a:complex)
          (p:(complex)list) +
          (order:complex->(complex)list->num) (a:complex)
          (q:(complex)list))))
         ((poly_mul:(complex)list->(complex)list->(complex)list)
          (p:(complex)list)
         (q:(complex)list)) [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_CHOOSE_THEN (parse_term "r: complex list") STRIP_ASSUME_TAC
  (SPEC (parse_term "a:complex")
     (MATCH_MP ORDER_DECOMP (ASSUME (parse_term "~(poly p = poly [])"))))),4,7,6,18;
        (poly_divides:(complex)list->(complex)list->bool)
        ((poly_exp:(complex)list->num->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        ((order:complex->(complex)list->num) (a:complex)
         (p:(complex)list) +
         (order:complex->(complex)list->num) (a:complex)
         (q:(complex)list)))
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (p:(complex)list)
        (q:(complex)list)) /\
        ~(poly_divides:(complex)list->(complex)list->bool)
         ((poly_exp:(complex)list->num->(complex)list)
          [(complex_neg:complex->complex) (a:complex);
           (Cx:real->complex) ((real_of_num:num->real)1)]
         ((SUC:num->num)
         ((order:complex->(complex)list->num) (a:complex)
          (p:(complex)list) +
          (order:complex->(complex)list->num) (a:complex)
          (q:(complex)list))))
         ((poly_mul:(complex)list->(complex)list->(complex)list)
          (p:(complex)list)
         (q:(complex)list)) [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,7,6,17,37;
        (order:complex->(complex)list->num) (a:complex)
        (p:(complex)list) +
        (order:complex->(complex)list->num) (a:complex)
        (q:(complex)list) =
        (order:complex->(complex)list->num) (a:complex)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (p:(complex)list)
        (q:(complex)list)) /\
        ~((poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
          (q:(complex)list)) =
          (poly:(complex)list->complex->complex) []) [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM ORDER]),4,7,6,38;
        (order:complex->(complex)list->num) (a:complex)
        (p:(complex)list) +
        (order:complex->(complex)list->num) (a:complex)
        (q:(complex)list) =
        (order:complex->(complex)list->num) (a:complex)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (p:(complex)list)
        (q:(complex)list)) /\
        ~((poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
          (q:(complex)list)) =
          (poly:(complex)list->complex->complex) [])
        ==> (order:complex->(complex)list->num) (a:complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             (p:(complex)list)
            (q:(complex)list)) =
            (order:complex->(complex)list->num) (a:complex)
            (p:(complex)list) +
            (order:complex->(complex)list->num) (a:complex)
            (q:(complex)list) [40]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),4,7,6;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(order:complex->(complex)list->num) (a:complex) (p:(complex)list) +\n(order:complex->(complex)list->num) (a:complex) (q:(complex)list) =\n(order:complex->(complex)list->num) (a:complex)\n((poly_mul:(complex)list->(complex)list->(complex)list) (p:(complex)list)\n(q:(complex)list)) /\\\n~((poly:(complex)list->complex->complex)\n  ((poly_mul:(complex)list->(complex)list->(complex)list) (p:(complex)list)\n  (q:(complex)list)) =\n  (poly:(complex)list->complex->complex) [])")
  MP_TAC),4,7,6,39,40;
      ~((poly:(complex)list->complex->complex) (p:(complex)list) =
        (poly:(complex)list->complex->complex) []) /\
      ~((poly:(complex)list->complex->complex) (q:(complex)list) =
        (poly:(complex)list->complex->complex) [])
      ==> (order:complex->(complex)list->num) (a:complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
          (q:(complex)list)) =
          (order:complex->(complex)list->num) (a:complex)
          (p:(complex)list) +
          (order:complex->(complex)list->num) (a:complex)
          (q:(complex)list) [41]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [POLY_ENTIRE; DE_MORGAN_THM]),4,41;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (MP_TAC th))),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Normalization of a polynomial.                                            *)
(* ------------------------------------------------------------------------- *)

let normalize = new_recursive_definition list_RECURSION
  `(normalize [] = []) /\
   (normalize (CONS h t) =
        if normalize t = [] then if h = Cx(&0) then [] else [h]
        else CONS h (normalize t))`;;

let POLY_NORMALIZE = Miz3_inline.prove
 (`!p. poly (normalize p) = poly p`,
  ("@binding:Complex/cpoly.ml:694:4:POLY_NORMALIZE:0", {miz|!(p:(complex)list).
    (poly:(complex)list->complex->complex)
    ((normalize:(complex)list->(complex)list) (p:(complex)list)) =
    (poly:(complex)list->complex->complex) (p:(complex)list) [1]
proof
  (poly:(complex)list->complex->complex)
  ((normalize:(complex)list->(complex)list) []) =
  (poly:(complex)list->complex->complex) [] [2]
    by REWRITE_TAC [normalize; poly];
  !(h:complex) (t:(complex)list).
      (poly:(complex)list->complex->complex)
      ((normalize:(complex)list->(complex)list) (t:(complex)list)) =
      (poly:(complex)list->complex->complex) (t:(complex)list)
      ==> (poly:(complex)list->complex->complex)
          ((normalize:(complex)list->(complex)list)
          ((CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list))) =
          (poly:(complex)list->complex->complex)
          ((CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list)) [3]
  proof
    let h be complex;
    let t be (complex)list;
    assume (poly:(complex)list->complex->complex)
           ((normalize:(complex)list->(complex)list) (t:(complex)list)) =
           (poly:(complex)list->complex->complex) (t:(complex)list) [4];
    (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
    ==> (poly:(complex)list->complex->complex)
        (if (normalize:(complex)list->(complex)list) (t:(complex)list) =
            []
         then if (h:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)
              then []
              else [(h:complex)]
         else (CONS:complex->(complex)list->(complex)list) (h:complex)
              ((normalize:(complex)list->(complex)list)
              (t:(complex)list))) =
        (poly:(complex)list->complex->complex)
        ((CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list)) [5]
    proof
      assume (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [6];
      (normalize:(complex)list->(complex)list) (t:(complex)list) = []
      ==> (poly:(complex)list->complex->complex) [] =
          (poly:(complex)list->complex->complex)
          ((CONS:complex->(complex)list->(complex)list)
           ((Cx:real->complex) ((real_of_num:num->real)0))
          (t:(complex)list)) [7]
      proof
        assume (normalize:(complex)list->(complex)list)
               (t:(complex)list) =
               [] [8];
        !(x:complex).
            (Cx:real->complex) ((real_of_num:num->real)0) =
            (complex_add:complex->complex->complex)
            ((Cx:real->complex) ((real_of_num:num->real)0))
            ((complex_mul:complex->complex->complex) (x:complex)
            ((Cx:real->complex) ((real_of_num:num->real)0))) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [COMPLEX_MUL_RZERO; COMPLEX_ADD_LID]),6,8;
        !(x:complex).
            (Cx:real->complex) ((real_of_num:num->real)0) =
            (complex_add:complex->complex->complex)
            ((Cx:real->complex) ((real_of_num:num->real)0))
            ((complex_mul:complex->complex->complex) (x:complex)
            ((poly:(complex)list->complex->complex)
             ((normalize:(complex)list->(complex)list)
             (t:(complex)list))
            (x:complex))) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [poly]),6,8,9;
        (poly:(complex)list->complex->complex)
        ((normalize:(complex)list->(complex)list) (t:(complex)list)) =
        (poly:(complex)list->complex->complex) (t:(complex)list)
        ==> (!(x:complex).
                 (Cx:real->complex) ((real_of_num:num->real)0) =
                 (complex_add:complex->complex->complex)
                 ((Cx:real->complex) ((real_of_num:num->real)0))
                 ((complex_mul:complex->complex->complex) (x:complex)
                 ((poly:(complex)list->complex->complex)
                  (t:(complex)list)
                 (x:complex)))) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),6,8,10;
        !(x:complex).
            (Cx:real->complex) ((real_of_num:num->real)0) =
            (complex_add:complex->complex->complex)
            ((Cx:real->complex) ((real_of_num:num->real)0))
            ((complex_mul:complex->complex->complex) (x:complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (x:complex))) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "poly (normalize t) = poly t")),4,6,8,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [poly; FUN_EQ_THM]),4,6,8,12;
      ~((normalize:(complex)list->(complex)list) (t:(complex)list) =
        [])
      ==> (poly:(complex)list->complex->complex)
          ((CONS:complex->(complex)list->(complex)list)
           ((Cx:real->complex) ((real_of_num:num->real)0))
          ((normalize:(complex)list->(complex)list) (t:(complex)list))) =
          (poly:(complex)list->complex->complex)
          ((CONS:complex->(complex)list->(complex)list)
           ((Cx:real->complex) ((real_of_num:num->real)0))
          (t:(complex)list)) [13]
      proof
        assume ~((normalize:(complex)list->(complex)list)
                 (t:(complex)list) =
                 []) [14];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [poly; FUN_EQ_THM]),4,6,14;
      (poly:(complex)list->complex->complex)
      (if (normalize:(complex)list->(complex)list) (t:(complex)list) =
          []
       then []
       else (CONS:complex->(complex)list->(complex)list)
            ((Cx:real->complex) ((real_of_num:num->real)0))
            ((normalize:(complex)list->(complex)list)
            (t:(complex)list))) =
      (poly:(complex)list->complex->complex)
      ((CONS:complex->(complex)list->(complex)list)
       ((Cx:real->complex) ((real_of_num:num->real)0))
      (t:(complex)list)) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,6,7,13;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,6,15;
    ~((h:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (poly:(complex)list->complex->complex)
        (if (normalize:(complex)list->(complex)list) (t:(complex)list) =
            []
         then if (h:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)
              then []
              else [(h:complex)]
         else (CONS:complex->(complex)list->(complex)list) (h:complex)
              ((normalize:(complex)list->(complex)list)
              (t:(complex)list))) =
        (poly:(complex)list->complex->complex)
        ((CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list)) [16]
    proof
      assume ~((h:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) [17];
      (normalize:(complex)list->(complex)list) (t:(complex)list) = []
      ==> (poly:(complex)list->complex->complex) [(h:complex)] =
          (poly:(complex)list->complex->complex)
          ((CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list)) [18]
      proof
        assume (normalize:(complex)list->(complex)list)
               (t:(complex)list) =
               [] [19];
        !(x:complex).
            (complex_add:complex->complex->complex) (h:complex)
            ((complex_mul:complex->complex->complex) (x:complex)
            ((Cx:real->complex) ((real_of_num:num->real)0))) =
            (complex_add:complex->complex->complex) (h:complex)
            ((complex_mul:complex->complex->complex) (x:complex)
            ((poly:(complex)list->complex->complex)
             ((normalize:(complex)list->(complex)list)
             (t:(complex)list))
            (x:complex))) [20]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [poly]),17,19;
        (poly:(complex)list->complex->complex)
        ((normalize:(complex)list->(complex)list) (t:(complex)list)) =
        (poly:(complex)list->complex->complex) (t:(complex)list)
        ==> (!(x:complex).
                 (complex_add:complex->complex->complex) (h:complex)
                 ((complex_mul:complex->complex->complex) (x:complex)
                 ((Cx:real->complex) ((real_of_num:num->real)0))) =
                 (complex_add:complex->complex->complex) (h:complex)
                 ((complex_mul:complex->complex->complex) (x:complex)
                 ((poly:(complex)list->complex->complex)
                  (t:(complex)list)
                 (x:complex)))) [21]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),17,19,20;
        !(x:complex).
            (complex_add:complex->complex->complex) (h:complex)
            ((complex_mul:complex->complex->complex) (x:complex)
            ((Cx:real->complex) ((real_of_num:num->real)0))) =
            (complex_add:complex->complex->complex) (h:complex)
            ((complex_mul:complex->complex->complex) (x:complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (x:complex))) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "poly (normalize t) = poly t")),4,17,19,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [poly; FUN_EQ_THM]),4,17,19,22;
      ~((normalize:(complex)list->(complex)list) (t:(complex)list) =
        [])
      ==> (poly:(complex)list->complex->complex)
          ((CONS:complex->(complex)list->(complex)list) (h:complex)
          ((normalize:(complex)list->(complex)list) (t:(complex)list))) =
          (poly:(complex)list->complex->complex)
          ((CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list)) [23]
      proof
        assume ~((normalize:(complex)list->(complex)list)
                 (t:(complex)list) =
                 []) [24];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [poly; FUN_EQ_THM]),4,17,24;
      (poly:(complex)list->complex->complex)
      (if (normalize:(complex)list->(complex)list) (t:(complex)list) =
          []
       then [(h:complex)]
       else (CONS:complex->(complex)list->(complex)list) (h:complex)
            ((normalize:(complex)list->(complex)list)
            (t:(complex)list))) =
      (poly:(complex)list->complex->complex)
      ((CONS:complex->(complex)list->(complex)list) (h:complex)
      (t:(complex)list)) [25]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,17,18,23;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,17,25;
    (poly:(complex)list->complex->complex)
    (if (normalize:(complex)list->(complex)list) (t:(complex)list) = []
     then if (h:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)
          then []
          else [(h:complex)]
     else (CONS:complex->(complex)list->(complex)list) (h:complex)
          ((normalize:(complex)list->(complex)list) (t:(complex)list))) =
    (poly:(complex)list->complex->complex)
    ((CONS:complex->(complex)list->(complex)list) (h:complex)
    (t:(complex)list)) [26]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "h = Cx(&0)")),4,5,16;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [normalize; poly]),4,26;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LENGTH_NORMALIZE_LE = Miz3_inline.prove
 (`!p. LENGTH(normalize p) <= LENGTH p`,
  ("@binding:Complex/cpoly.ml:703:4:LENGTH_NORMALIZE_LE:0", {miz|!(p:(complex)list). (LENGTH (normalize p) <= LENGTH p)
proof
  ((((<=) :num->num->bool)
    ((LENGTH :(complex)list->num)
     ((normalize :(complex)list->(complex)list) (NIL :(complex)list))))
   ((LENGTH :(complex)list->num) (NIL :(complex)list))) [base] by REWRITE_TAC [LENGTH; normalize; LE_REFL];
  now [step]
    let h be complex;
    let t be (complex)list;
    assume LENGTH (normalize t) <= LENGTH t [hyp];
    thus LENGTH (normalize (CONS h t)) <= LENGTH (CONS h t)
    proof
      LENGTH
      (if normalize t = []
       then if h = Cx (&0) then [] else [h]
       else CONS h (normalize t)) <=
      SUC (LENGTH t) [sufficient]
      proof
        now [first]
          assume (normalize t = []) [hyp2];
          thus LENGTH (if h = Cx (&0) then [] else [h]) <= SUC (LENGTH t)
          proof
            now [first2]
              assume h = Cx (&0) [hyp3];
              thus ((((<=) :num->num->bool)
                ((LENGTH :(complex)list->num) (NIL :(complex)list)))
               ((SUC :num->num) ((LENGTH :(complex)list->num) (t :(complex)list)))) by (REWRITE_TAC [LENGTH] THEN ARITH_TAC), hyp, hyp2, hyp3;
            end;
            now [second]
              assume ~(h = Cx (&0)) [hyp4];
              thus LENGTH [h] <= SUC (LENGTH t) by (REWRITE_TAC [LENGTH] THEN ARITH_TAC), hyp, hyp2, hyp4;
            end;
          qed by COND_CASES_TAC, hyp, hyp2, first2, second;
        end;
        now [second2]
          assume ~(normalize t = []) [hyp5];
          thus LENGTH (CONS h (normalize t)) <= SUC (LENGTH t) by ASM_REWRITE_TAC [LENGTH; LE_SUC], hyp, hyp5;
        end;
      qed by COND_CASES_TAC, hyp, first, second2;
    qed by REWRITE_TAC [LENGTH; normalize; LE_REFL], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The degree of a polynomial.                                               *)
(* ------------------------------------------------------------------------- *)

let degree = new_definition
  `degree p = PRE(LENGTH(normalize p))`;;

let DEGREE_ZERO = Miz3_inline.prove
 (`!p. (poly p = poly []) ==> (degree p = 0)`,
  ("@binding:Complex/cpoly.ml:716:4:DEGREE_ZERO:0", {miz|!(p:(complex)list).
    (poly:(complex)list->complex->complex) (p:(complex)list) =
    (poly:(complex)list->complex->complex) []
    ==> (degree:(complex)list->num) (p:(complex)list) = 0 [1]
proof
  let p be (complex)list;
  assume (poly:(complex)list->complex->complex) (p:(complex)list) =
         (poly:(complex)list->complex->complex) [] [2];
  (ALL:(complex->bool)->(complex)list->bool)
  (\(c:complex).
       (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
  []
  ==> (normalize:(complex)list->(complex)list) [] = [] [3]
    from REWRITE_TAC [normalize; ALL];
  !(h:complex) (t:(complex)list).
      ((ALL:(complex->bool)->(complex)list->bool)
       (\(c:complex).
            (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
       (t:(complex)list)
       ==> (normalize:(complex)list->(complex)list) (t:(complex)list) =
           [])
      ==> (ALL:(complex->bool)->(complex)list->bool)
          (\(c:complex).
               (c:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
          ((CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list))
      ==> (normalize:(complex)list->(complex)list)
          ((CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list)) =
          [] [4]
  proof
    let h be complex;
    let t be (complex)list;
    assume (ALL:(complex->bool)->(complex)list->bool)
           (\(c:complex).
                (c:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0))
           (t:(complex)list)
           ==> (normalize:(complex)list->(complex)list)
               (t:(complex)list) =
               [] [5];
    (ALL:(complex->bool)->(complex)list->bool)
    (\(c:complex).
         (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    (t:(complex)list)
    ==> (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
    ==> (if (normalize:(complex)list->(complex)list) (t:(complex)list) =
            []
         then if (h:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)
              then []
              else [(h:complex)]
         else (CONS:complex->(complex)list->(complex)list) (h:complex)
              ((normalize:(complex)list->(complex)list)
              (t:(complex)list))) =
        [] [6]
    proof
      assume (ALL:(complex->bool)->(complex)list->bool)
             (\(c:complex).
                  (c:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0))
             (t:(complex)list) [7];
      assume (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [8];
      (normalize:(complex)list->(complex)list) (t:(complex)list) = [] [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,8,7,7;
      (if (normalize:(complex)list->(complex)list) (t:(complex)list) =
          []
       then []
       else (CONS:complex->(complex)list->(complex)list)
            ((Cx:real->complex) ((real_of_num:num->real)0))
            ((normalize:(complex)list->(complex)list)
            (t:(complex)list))) =
      [] [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN (parse_term "normalize t = []") (fun th -> REWRITE_TAC [th])),5,8,7,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,8,7,10;
    (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
    (ALL:(complex->bool)->(complex)list->bool)
    (\(c:complex).
         (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    (t:(complex)list)
    ==> (if (normalize:(complex)list->(complex)list) (t:(complex)list) =
            []
         then if (h:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)
              then []
              else [(h:complex)]
         else (CONS:complex->(complex)list->(complex)list) (h:complex)
              ((normalize:(complex)list->(complex)list)
              (t:(complex)list))) =
        [] [11] by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [normalize; ALL]),5,11;
  !(p:(complex)list).
      (ALL:(complex->bool)->(complex)list->bool)
      (\(c:complex).
           (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
      (p:(complex)list)
      ==> (normalize:(complex)list->(complex)list) (p:(complex)list) =
          [] [12] by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
  !(p:(complex)list).
      (poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) []
      ==> (normalize:(complex)list->(complex)list) (p:(complex)list) =
          [] [13] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [POLY_ZERO]),12;
  (poly:(complex)list->complex->complex) (p:(complex)list) =
  (poly:(complex)list->complex->complex) []
  ==> (normalize:(complex)list->(complex)list) (p:(complex)list) = [] [14]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "p:complex list"), (parse_term "p:complex list"))),13;
  (normalize:(complex)list->(complex)list) (p:(complex)list) = [] [15]
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),2,14;
  (PRE:num->num) ((LENGTH:(complex)list->num) []) = 0 [16]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LENGTH; PRE]),2;
  (PRE:num->num)
  ((LENGTH:(complex)list->num)
  ((normalize:(complex)list->(complex)list) (p:(complex)list))) =
  0 [17]
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "normalize p = []") SUBST1_TAC),2,15,16;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [degree]),2,17;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show that the degree is welldefined.                                      *)
(* ------------------------------------------------------------------------- *)

let POLY_CONS_EQ = Miz3_inline.prove
 (`(poly (CONS h1 t1) = poly (CONS h2 t2)) <=>
   (h1 = h2) /\ (poly t1 = poly t2)`,
  ("@binding:Complex/cpoly.ml:732:4:POLY_CONS_EQ:0", {miz|parameter h1 h2 be complex;
parameter t1 t2 be (complex)list;
((poly:(complex)list->complex->complex)
 ((CONS:complex->(complex)list->(complex)list) (h1:complex)
 (t1:(complex)list)) =
 (poly:(complex)list->complex->complex)
 ((CONS:complex->(complex)list->(complex)list) (h2:complex)
 (t2:(complex)list))) =
((h1:complex) = (h2:complex) /\
 (poly:(complex)list->complex->complex) (t1:(complex)list) =
 (poly:(complex)list->complex->complex) (t2:(complex)list)) [1]
proof
  (!(x:complex).
       (poly:(complex)list->complex->complex)
       ((poly_add:(complex)list->(complex)list->(complex)list)
        ((CONS:complex->(complex)list->(complex)list) (h1:complex)
        (t1:(complex)list))
       ((poly_neg:(complex)list->(complex)list)
       ((CONS:complex->(complex)list->(complex)list) (h2:complex)
       (t2:(complex)list))))
       (x:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0))
  ==> (complex_add:complex->complex->complex) (h1:complex)
      ((complex_neg:complex->complex) (h2:complex)) =
      (Cx:real->complex) ((real_of_num:num->real)0) /\
      (!(x:complex).
           (poly:(complex)list->complex->complex)
           ((poly_add:(complex)list->(complex)list->(complex)list)
            (t1:(complex)list)
           ((poly_neg:(complex)list->(complex)list) (t2:(complex)list)))
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)) [2]
  proof
    assume !(x:complex).
               (poly:(complex)list->complex->complex)
               ((poly_add:(complex)list->(complex)list->(complex)list)
                ((CONS:complex->(complex)list->(complex)list)
                 (h1:complex)
                (t1:(complex)list))
               ((poly_neg:(complex)list->(complex)list)
               ((CONS:complex->(complex)list->(complex)list)
                (h2:complex)
               (t2:(complex)list))))
               (x:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0) [3];
    (poly:(complex)list->complex->complex)
    ((poly_add:(complex)list->(complex)list->(complex)list)
     ((CONS:complex->(complex)list->(complex)list) (h1:complex)
     (t1:(complex)list))
    ((poly_neg:(complex)list->(complex)list)
    ((CONS:complex->(complex)list->(complex)list) (h2:complex)
    (t2:(complex)list)))) =
    (poly:(complex)list->complex->complex) [] [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [poly; FUN_EQ_THM]),3;
    (complex_add:complex->complex->complex) (h1:complex)
    ((complex_mul:complex->complex->complex)
     ((complex_neg:complex->complex)
     ((Cx:real->complex) ((real_of_num:num->real)1)))
    (h2:complex)) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    (poly:(complex)list->complex->complex)
    ((poly_add:(complex)list->(complex)list->(complex)list)
     (t1:(complex)list)
    ((poly_cmul:complex->(complex)list->(complex)list)
     ((complex_neg:complex->complex)
     ((Cx:real->complex) ((real_of_num:num->real)1)))
    (t2:(complex)list))) =
    (poly:(complex)list->complex->complex) []
    ==> (complex_add:complex->complex->complex) (h1:complex)
        ((complex_neg:complex->complex) (h2:complex)) =
        (Cx:real->complex) ((real_of_num:num->real)0) /\
        (!(x:complex).
             (poly:(complex)list->complex->complex)
             ((poly_add:(complex)list->(complex)list->(complex)list)
              (t1:(complex)list)
             ((poly_cmul:complex->(complex)list->(complex)list)
              ((complex_neg:complex->complex)
              ((Cx:real->complex) ((real_of_num:num->real)1)))
             (t2:(complex)list)))
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [5]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [poly; COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]),3;
    (poly:(complex)list->complex->complex)
    ((CONS:complex->(complex)list->(complex)list)
     ((complex_add:complex->complex->complex) (h1:complex)
     ((complex_mul:complex->complex->complex)
      ((complex_neg:complex->complex)
      ((Cx:real->complex) ((real_of_num:num->real)1)))
     (h2:complex)))
    ((poly_add:(complex)list->(complex)list->(complex)list)
     (t1:(complex)list)
    ((poly_cmul:complex->(complex)list->(complex)list)
     ((complex_neg:complex->complex)
     ((Cx:real->complex) ((real_of_num:num->real)1)))
    (t2:(complex)list)))) =
    (poly:(complex)list->complex->complex) []
    ==> (complex_add:complex->complex->complex) (h1:complex)
        ((complex_neg:complex->complex) (h2:complex)) =
        (Cx:real->complex) ((real_of_num:num->real)0) /\
        (!(x:complex).
             (poly:(complex)list->complex->complex)
             ((poly_add:(complex)list->(complex)list->(complex)list)
              (t1:(complex)list)
             ((poly_cmul:complex->(complex)list->(complex)list)
              ((complex_neg:complex->complex)
              ((Cx:real->complex) ((real_of_num:num->real)1)))
             (t2:(complex)list)))
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP POLY_ZERO_LEMMA))),3,5;
    (poly:(complex)list->complex->complex)
    ((poly_add:(complex)list->(complex)list->(complex)list)
     ((CONS:complex->(complex)list->(complex)list) (h1:complex)
     (t1:(complex)list))
    ((poly_neg:(complex)list->(complex)list)
    ((CONS:complex->(complex)list->(complex)list) (h2:complex)
    (t2:(complex)list)))) =
    (poly:(complex)list->complex->complex) []
    ==> (complex_add:complex->complex->complex) (h1:complex)
        ((complex_neg:complex->complex) (h2:complex)) =
        (Cx:real->complex) ((real_of_num:num->real)0) /\
        (!(x:complex).
             (poly:(complex)list->complex->complex)
             ((poly_add:(complex)list->(complex)list->(complex)list)
              (t1:(complex)list)
             ((poly_neg:(complex)list->(complex)list)
             (t2:(complex)list)))
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly_neg; poly_cmul; poly_add; NOT_CONS_NIL; HD; TL]),3,6;
  qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "(poly:(complex)list->complex->complex)\n((poly_add:(complex)list->(complex)list->(complex)list)\n ((CONS:complex->(complex)list->(complex)list) (h1:complex)\n (t1:(complex)list))\n((poly_neg:(complex)list->(complex)list)\n((CONS:complex->(complex)list->(complex)list) (h2:complex)\n(t2:(complex)list)))) =\n(poly:(complex)list->complex->complex) []")
  MP_TAC),3,4,7;
  (!(x:complex).
       (complex_add:complex->complex->complex)
       ((poly:(complex)list->complex->complex)
        ((CONS:complex->(complex)list->(complex)list) (h1:complex)
        (t1:(complex)list))
       (x:complex))
       ((complex_neg:complex->complex)
       ((poly:(complex)list->complex->complex)
        ((CONS:complex->(complex)list->(complex)list) (h2:complex)
        (t2:(complex)list))
       (x:complex))) =
       (Cx:real->complex) ((real_of_num:num->real)0))
  ==> (complex_add:complex->complex->complex) (h1:complex)
      ((complex_neg:complex->complex) (h2:complex)) =
      (Cx:real->complex) ((real_of_num:num->real)0) /\
      (!(x:complex).
           (complex_add:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (t1:(complex)list)
           (x:complex))
           ((complex_neg:complex->complex)
           ((poly:(complex)list->complex->complex) (t2:(complex)list)
           (x:complex))) =
           (Cx:real->complex) ((real_of_num:num->real)0)) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM POLY_NEG; GSYM POLY_ADD]),2;
  (!(x:complex).
       (poly:(complex)list->complex->complex)
       ((CONS:complex->(complex)list->(complex)list) (h1:complex)
       (t1:(complex)list))
       (x:complex) =
       (poly:(complex)list->complex->complex)
       ((CONS:complex->(complex)list->(complex)list) (h2:complex)
       (t2:(complex)list))
       (x:complex))
  ==> (h1:complex) = (h2:complex) /\
      (!(x:complex).
           (poly:(complex)list->complex->complex) (t1:(complex)list)
           (x:complex) =
           (poly:(complex)list->complex->complex) (t2:(complex)list)
           (x:complex)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [SIMPLE_COMPLEX_ARITH
     (parse_term
        "((a:complex) = (b:complex)) =\n(complex_add:complex->complex->complex) (a:complex)\n((complex_neg:complex->complex) (b:complex)) =\n(Cx:real->complex) ((real_of_num:num->real)0)")]),8;
  (h1:complex) = (h2:complex) /\
  (!(x:complex).
       (poly:(complex)list->complex->complex) (t1:(complex)list)
       (x:complex) =
       (poly:(complex)list->complex->complex) (t2:(complex)list)
       (x:complex))
  ==> (!(x:complex).
           (poly:(complex)list->complex->complex)
           ((CONS:complex->(complex)list->(complex)list) (h1:complex)
           (t1:(complex)list))
           (x:complex) =
           (poly:(complex)list->complex->complex)
           ((CONS:complex->(complex)list->(complex)list) (h2:complex)
           (t2:(complex)list))
           (x:complex)) [10] from SIMP_TAC [poly];
  (!(x:complex).
       (poly:(complex)list->complex->complex)
       ((CONS:complex->(complex)list->(complex)list) (h1:complex)
       (t1:(complex)list))
       (x:complex) =
       (poly:(complex)list->complex->complex)
       ((CONS:complex->(complex)list->(complex)list) (h2:complex)
       (t2:(complex)list))
       (x:complex)) =
  ((h1:complex) = (h2:complex) /\
   (!(x:complex).
        (poly:(complex)list->complex->complex) (t1:(complex)list)
        (x:complex) =
        (poly:(complex)list->complex->complex) (t2:(complex)list)
        (x:complex))) [11] by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),9,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM]),11;
|miz}));;

let POLY_NORMALIZE_ZERO = Miz3_inline.prove
 (`!p. (poly p = poly []) <=> (normalize p = [])`,
  ("@binding:Complex/cpoly.ml:744:4:POLY_NORMALIZE_ZERO:0", {miz|!(p:(complex)list). (poly p = poly [] <=> normalize p = [])
proof
  (forall p. ALL (\c. c = Cx (&0)) p <=> normalize p = []) [sufficient]
  proof
    (ALL (\c. c = Cx (&0)) [] <=> normalize [] = []) [base] by REWRITE_TAC [ALL; normalize];
    now [step]
      let h be complex;
      let t be (complex)list;
      assume (ALL (\c. c = Cx (&0)) t <=> normalize t = []) [hyp];
      thus (ALL (\c. c = Cx (&0)) (CONS h t) <=> normalize (CONS h t) = [])
      proof
        (h = Cx (&0) /\ ALL (\c. c = Cx (&0)) t <=>
        (if normalize t = []
         then if h = Cx (&0) then [] else [h]
         else CONS h (normalize t)) =
        []) [sufficient2]
        proof
          cases;
          suppose (normalize t = []) [case_hyp];
            (h = Cx (&0) <=> (if h = Cx (&0) then [] else [h]) = []) [sufficient3]
            proof
              now [first]
                assume h = Cx (&0) [hyp2];
                thus ((((=) :bool->bool->bool) (T :bool))
                 ((((=) :(complex)list->(complex)list->bool) (NIL :(complex)list))
                  (NIL :(complex)list))) by ASM_REWRITE_TAC [NOT_CONS_NIL], hyp, case_hyp, hyp2;
              end;
              now [second]
                assume ~(h = Cx (&0)) [hyp3];
                thus (false <=> [h] = []) by ASM_REWRITE_TAC [NOT_CONS_NIL], hyp, case_hyp, hyp3;
              end;
            qed by COND_CASES_TAC, hyp, case_hyp, first, second;
          qed by ASM_REWRITE_TAC [], hyp, case_hyp, sufficient3;
          suppose ~(normalize t = []) [case_hyp2];
          qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [NOT_CONS_NIL]), hyp, case_hyp2;
        end;
      qed by REWRITE_TAC [ALL; normalize], sufficient2;
    end;
  qed by LIST_INDUCT_TAC, base, step;
qed by REWRITE_TAC [POLY_ZERO], sufficient;
|miz}));;

let POLY_NORMALIZE_EQ_LEMMA = Miz3_inline.prove
 (`!p q. (poly p = poly q) ==> (normalize p = normalize q)`,
  ("@binding:Complex/cpoly.ml:752:4:POLY_NORMALIZE_EQ_LEMMA:0", {miz|!(p:(complex)list) (q:(complex)list). (poly p = poly q ==> normalize p = normalize q)
proof
  forall q. poly [] = poly q ==> normalize [] = normalize q [base] by MESON_TAC [POLY_NORMALIZE_ZERO];
  now [step]
    let h be complex;
    let t be (complex)list;
    assume forall q. poly t = poly q ==> normalize t = normalize q [hyp];
    thus forall q.
        poly (CONS h t) = poly q ==> normalize (CONS h t) = normalize q
    proof
      (poly (CONS h t) = poly [] ==> normalize (CONS h t) = normalize []) [base2] by MESON_TAC [POLY_NORMALIZE_ZERO], hyp;
      now [step2]
        let h' be complex;
        let t' be (complex)list;
        assume poly (CONS h t) = poly t' ==> normalize (CONS h t) = normalize t' [hyp2];
        thus poly (CONS h t) = poly (CONS h' t')
        ==> normalize (CONS h t) = normalize (CONS h' t')
        proof
          h = h' /\ poly t = poly t'
          ==> normalize (CONS h t) = normalize (CONS h' t') [sufficient]
          proof
            assume h = h' /\ poly t = poly t' [hyp3];
            h = h' [part] by MESON_TAC, hyp3;
            poly t = poly t' [part2] by MESON_TAC, hyp3;
            (if normalize t = []
             then if h' = Cx (&0) then [] else [h']
             else CONS h' (normalize t)) =
            (if normalize t' = []
             then if h' = Cx (&0) then [] else [h']
             else CONS h' (normalize t')) [sufficient2]
            proof
              (poly t = poly t' ==> normalize t = normalize t')
              ==> (if normalize t = []
                   then if h' = Cx (&0) then [] else [h']
                   else CONS h' (normalize t)) =
                  (if normalize t' = []
                   then if h' = Cx (&0) then [] else [h']
                   else CONS h' (normalize t')) [sufficient3]
              proof
                normalize t = normalize t'
                ==> (if normalize t = []
                     then if h' = Cx (&0) then [] else [h']
                     else CONS h' (normalize t)) =
                    (if normalize t' = []
                     then if h' = Cx (&0) then [] else [h']
                     else CONS h' (normalize t')) [sufficient4] by (DISCH_THEN SUBST1_TAC THEN REFL_TAC), hyp2, part, part2;
              qed by ASM_REWRITE_TAC [], hyp2, part, part2, sufficient4;
            qed by FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "t':complex list"))), hyp, hyp2, part, part2, sufficient3;
          qed by ASM_REWRITE_TAC [normalize], hyp, hyp2, part, part2, sufficient2;
        qed by REWRITE_TAC [POLY_CONS_EQ], sufficient;
      end;
    qed by LIST_INDUCT_TAC, base2, step2;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let POLY_NORMALIZE_EQ = Miz3_inline.prove
 (`!p q. (poly p = poly q) <=> (normalize p = normalize q)`,
  ("@binding:Complex/cpoly.ml:763:4:POLY_NORMALIZE_EQ:0", {miz|!(p:(complex)list) (q:(complex)list). (poly p = poly q <=> normalize p = normalize q) by MESON_TAC [POLY_NORMALIZE_EQ_LEMMA; POLY_NORMALIZE];
|miz}));;

let DEGREE_WELLDEF = Miz3_inline.prove
 (`!p q. (poly p = poly q) ==> (degree p = degree q)`,
  ("@binding:Complex/cpoly.ml:767:4:DEGREE_WELLDEF:0", {miz|!(p:(complex)list) (q:(complex)list). (poly p = poly q ==> degree p = degree q) by SIMP_TAC [degree; POLY_NORMALIZE_EQ];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Degree of a product with a power of linear terms.                         *)
(* ------------------------------------------------------------------------- *)

let NORMALIZE_EQ = Miz3_inline.prove
 (`!p. ~(LAST p = Cx(&0)) ==> (normalize p = p)`,
  ("@binding:Complex/cpoly.ml:775:4:NORMALIZE_EQ:0", {miz|!(p:(complex)list). (~(LAST p = Cx (&0)) ==> normalize p = p)
proof
  (~(LAST [] = Cx (&0)) ==> normalize [] = []) /\
  (forall a0 a1.
       (~(LAST a1 = Cx (&0)) ==> normalize a1 = a1)
       ==> ~(LAST (CONS a0 a1) = Cx (&0))
       ==> normalize (CONS a0 a1) = CONS a0 a1) [sufficient]
  proof
    forall a0 a1.
        (~(LAST a1 = Cx (&0)) ==> normalize a1 = a1)
        ==> ~((if a1 = [] then a0 else LAST a1) = Cx (&0))
        ==> (if normalize a1 = []
             then if a0 = Cx (&0) then [] else [a0]
             else CONS a0 (normalize a1)) =
            CONS a0 a1 [sufficient2]
    proof
      let a0 be complex;
      let a1 be (complex)list;
    qed by REPEAT (then_ COND_CASES_TAC (ASM_SIMP_TAC [normalize]));
  qed by REWRITE_TAC [normalize; LAST], sufficient2;
qed by MATCH_MP_TAC list_INDUCT, sufficient;
|miz}));;

let NORMAL_DEGREE = Miz3_inline.prove
 (`!p. ~(LAST p = Cx(&0)) ==> (degree p = LENGTH p - 1)`,
  ("@binding:Complex/cpoly.ml:781:4:NORMAL_DEGREE:0", {miz|!(p:(complex)list). (~(LAST p = Cx (&0)) ==> degree p = LENGTH p - 1)
proof
  forall p. ~(LAST p = Cx (&0)) ==> PRE (LENGTH p) = LENGTH p - 1 [sufficient]
  proof
    let p be (complex)list;
    assume ~(LAST p = Cx (&0)) [hyp];
  qed by ARITH_TAC, hyp;
qed by SIMP_TAC [degree; NORMALIZE_EQ], sufficient;
|miz}));;

let LAST_LINEAR_MUL_LEMMA = Miz3_inline.prove
 (`!p a b x.
     LAST(a ## p ++ CONS x (b ## p)) = if p = [] then x else b * LAST(p)`,
  ("@binding:Complex/cpoly.ml:785:4:LAST_LINEAR_MUL_LEMMA:0", {miz|!(p:(complex)list) (a:complex) (b:complex) (x:complex).
    (LAST:(complex)list->complex)
    ((poly_add:(complex)list->(complex)list->(complex)list)
     ((poly_cmul:complex->(complex)list->(complex)list) (a:complex)
     (p:(complex)list))
    ((CONS:complex->(complex)list->(complex)list) (x:complex)
    ((poly_cmul:complex->(complex)list->(complex)list) (b:complex)
    (p:(complex)list)))) =
    (if (p:(complex)list) = []
     then (x:complex)
     else (complex_mul:complex->complex->complex) (b:complex)
          ((LAST:(complex)list->complex) (p:(complex)list))) [1]
proof
  (((!) :(complex->bool)->bool)
   (\(a :complex).
    (((!) :(complex->bool)->bool)
     (\(b :complex).
      (((!) :(complex->bool)->bool)
       (\(x :complex).
        ((((=) :complex->complex->bool)
          ((LAST :(complex)list->complex)
           (((poly_add :(complex)list->(complex)list->(complex)list)
             (((poly_cmul :complex->(complex)list->(complex)list)
               (a :complex)) (NIL :(complex)list)))
            (((CONS :complex->(complex)list->(complex)list)
              (x :complex))
             (((poly_cmul :complex->(complex)list->(complex)list)
               (b :complex)) (NIL :(complex)list))))))
         ((((COND :bool->complex->complex->complex)
            ((((=) :(complex)list->(complex)list->bool)
              (NIL :(complex)list)) (NIL :(complex)list)))
           (x :complex))
          (((complex_mul :complex->complex->complex) (b :complex))
           ((LAST :(complex)list->complex) (NIL :(complex)list))))))))))) [2]
    by REWRITE_TAC [poly_cmul; poly_add; LAST; HD; TL; NOT_CONS_NIL];
  !(h:complex) (t:(complex)list).
      (!(a:complex) (b:complex) (x:complex).
           (LAST:(complex)list->complex)
           ((poly_add:(complex)list->(complex)list->(complex)list)
            ((poly_cmul:complex->(complex)list->(complex)list)
             (a:complex)
            (t:(complex)list))
           ((CONS:complex->(complex)list->(complex)list) (x:complex)
           ((poly_cmul:complex->(complex)list->(complex)list)
            (b:complex)
           (t:(complex)list)))) =
           (if (t:(complex)list) = []
            then (x:complex)
            else (complex_mul:complex->complex->complex) (b:complex)
                 ((LAST:(complex)list->complex) (t:(complex)list))))
      ==> (!(a:complex) (b:complex) (x:complex).
               (LAST:(complex)list->complex)
               ((poly_add:(complex)list->(complex)list->(complex)list)
                ((poly_cmul:complex->(complex)list->(complex)list)
                 (a:complex)
                ((CONS:complex->(complex)list->(complex)list)
                 (h:complex)
                (t:(complex)list)))
               ((CONS:complex->(complex)list->(complex)list)
                (x:complex)
               ((poly_cmul:complex->(complex)list->(complex)list)
                (b:complex)
               ((CONS:complex->(complex)list->(complex)list)
                (h:complex)
               (t:(complex)list))))) =
               (if (CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                   (t:(complex)list) =
                   []
                then (x:complex)
                else (complex_mul:complex->complex->complex)
                     (b:complex)
                     ((LAST:(complex)list->complex)
                     ((CONS:complex->(complex)list->(complex)list)
                      (h:complex)
                     (t:(complex)list))))) [3]
  proof
    let h be complex;
    let t be (complex)list;
    assume !(a:complex) (b:complex) (x:complex).
               (LAST:(complex)list->complex)
               ((poly_add:(complex)list->(complex)list->(complex)list)
                ((poly_cmul:complex->(complex)list->(complex)list)
                 (a:complex)
                (t:(complex)list))
               ((CONS:complex->(complex)list->(complex)list)
                (x:complex)
               ((poly_cmul:complex->(complex)list->(complex)list)
                (b:complex)
               (t:(complex)list)))) =
               (if (t:(complex)list) = []
                then (x:complex)
                else (complex_mul:complex->complex->complex)
                     (b:complex)
                     ((LAST:(complex)list->complex) (t:(complex)list))) [4];
    !(x:complex) (a:complex) (b:complex).
        (if (poly_add:(complex)list->(complex)list->(complex)list)
            ((poly_cmul:complex->(complex)list->(complex)list)
             (a:complex)
            (t:(complex)list))
            ((CONS:complex->(complex)list->(complex)list)
             ((complex_mul:complex->complex->complex) (b:complex)
             (h:complex))
            ((poly_cmul:complex->(complex)list->(complex)list)
             (b:complex)
            (t:(complex)list))) =
            []
         then (complex_add:complex->complex->complex)
              ((complex_mul:complex->complex->complex) (a:complex)
              (h:complex))
              (x:complex)
         else (LAST:(complex)list->complex)
              ((poly_add:(complex)list->(complex)list->(complex)list)
               ((poly_cmul:complex->(complex)list->(complex)list)
                (a:complex)
               (t:(complex)list))
              ((CONS:complex->(complex)list->(complex)list)
               ((complex_mul:complex->complex->complex) (b:complex)
               (h:complex))
              ((poly_cmul:complex->(complex)list->(complex)list)
               (b:complex)
              (t:(complex)list))))) =
        (complex_mul:complex->complex->complex) (b:complex)
        (if (t:(complex)list) = []
         then (h:complex)
         else (LAST:(complex)list->complex) (t:(complex)list)) [5]
    proof
      let x a b be complex;
      ~((poly_add:(complex)list->(complex)list->(complex)list)
        ((poly_cmul:complex->(complex)list->(complex)list) (a:complex)
        [])
        ((CONS:complex->(complex)list->(complex)list)
         ((complex_mul:complex->complex->complex) (b:complex)
         (h:complex))
        ((poly_cmul:complex->(complex)list->(complex)list) (b:complex)
        [])) =
        []) [6]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [poly_cmul; poly_add; NOT_CONS_NIL]),4;
      !(h':complex) (t':(complex)list).
          ~((poly_add:(complex)list->(complex)list->(complex)list)
            ((poly_cmul:complex->(complex)list->(complex)list)
             (a:complex)
            (t':(complex)list))
            ((CONS:complex->(complex)list->(complex)list)
             ((complex_mul:complex->complex->complex) (b:complex)
             (h:complex))
            ((poly_cmul:complex->(complex)list->(complex)list)
             (b:complex)
            (t':(complex)list))) =
            [])
          ==> ~((poly_add:(complex)list->(complex)list->(complex)list)
                ((poly_cmul:complex->(complex)list->(complex)list)
                 (a:complex)
                ((CONS:complex->(complex)list->(complex)list)
                 (h':complex)
                (t':(complex)list)))
                ((CONS:complex->(complex)list->(complex)list)
                 ((complex_mul:complex->complex->complex) (b:complex)
                 (h:complex))
                ((poly_cmul:complex->(complex)list->(complex)list)
                 (b:complex)
                ((CONS:complex->(complex)list->(complex)list)
                 (h':complex)
                (t':(complex)list)))) =
                []) [7]
      proof
        let h' be complex;
        let t' be (complex)list;
        assume ~((poly_add:(complex)list->(complex)list->(complex)list)
                 ((poly_cmul:complex->(complex)list->(complex)list)
                  (a:complex)
                 (t':(complex)list))
                 ((CONS:complex->(complex)list->(complex)list)
                  ((complex_mul:complex->complex->complex) (b:complex)
                  (h:complex))
                 ((poly_cmul:complex->(complex)list->(complex)list)
                  (b:complex)
                 (t':(complex)list))) =
                 []) [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [poly_cmul; poly_add; NOT_CONS_NIL]),4,8;
      !(t:(complex)list).
          ~((poly_add:(complex)list->(complex)list->(complex)list)
            ((poly_cmul:complex->(complex)list->(complex)list)
             (a:complex)
            (t:(complex)list))
            ((CONS:complex->(complex)list->(complex)list)
             ((complex_mul:complex->complex->complex) (b:complex)
             (h:complex))
            ((poly_cmul:complex->(complex)list->(complex)list)
             (b:complex)
            (t:(complex)list))) =
            []) [9] by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,6,7;
      ~((poly_add:(complex)list->(complex)list->(complex)list)
        ((poly_cmul:complex->(complex)list->(complex)list) (a:complex)
        (t:(complex)list))
        ((CONS:complex->(complex)list->(complex)list)
         ((complex_mul:complex->complex->complex) (b:complex)
         (h:complex))
        ((poly_cmul:complex->(complex)list->(complex)list) (b:complex)
        (t:(complex)list))) =
        []) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "t:complex list"), (parse_term "t:complex list"))),4,9;
      ~((poly_add:(complex)list->(complex)list->(complex)list)
        ((poly_cmul:complex->(complex)list->(complex)list) (a:complex)
        (t:(complex)list))
        ((CONS:complex->(complex)list->(complex)list)
         ((complex_mul:complex->complex->complex) (b:complex)
         (h:complex))
        ((poly_cmul:complex->(complex)list->(complex)list) (b:complex)
        (t:(complex)list))) =
        [])
      ==> (if (poly_add:(complex)list->(complex)list->(complex)list)
              ((poly_cmul:complex->(complex)list->(complex)list)
               (a:complex)
              (t:(complex)list))
              ((CONS:complex->(complex)list->(complex)list)
               ((complex_mul:complex->complex->complex) (b:complex)
               (h:complex))
              ((poly_cmul:complex->(complex)list->(complex)list)
               (b:complex)
              (t:(complex)list))) =
              []
           then (complex_add:complex->complex->complex)
                ((complex_mul:complex->complex->complex) (a:complex)
                (h:complex))
                (x:complex)
           else (LAST:(complex)list->complex)
                ((poly_add:(complex)list->(complex)list->(complex)list)
                 ((poly_cmul:complex->(complex)list->(complex)list)
                  (a:complex)
                 (t:(complex)list))
                ((CONS:complex->(complex)list->(complex)list)
                 ((complex_mul:complex->complex->complex) (b:complex)
                 (h:complex))
                ((poly_cmul:complex->(complex)list->(complex)list)
                 (b:complex)
                (t:(complex)list))))) =
          (complex_mul:complex->complex->complex) (b:complex)
          (if (t:(complex)list) = []
           then (h:complex)
           else (LAST:(complex)list->complex) (t:(complex)list)) [11]
      proof
        assume ~((poly_add:(complex)list->(complex)list->(complex)list)
                 ((poly_cmul:complex->(complex)list->(complex)list)
                  (a:complex)
                 (t:(complex)list))
                 ((CONS:complex->(complex)list->(complex)list)
                  ((complex_mul:complex->complex->complex) (b:complex)
                  (h:complex))
                 ((poly_cmul:complex->(complex)list->(complex)list)
                  (b:complex)
                 (t:(complex)list))) =
                 []) [12];
        (t:(complex)list) = []
        ==> (complex_mul:complex->complex->complex) (b:complex)
            (h:complex) =
            (complex_mul:complex->complex->complex) (b:complex)
            (if (T:bool)
             then (h:complex)
             else (LAST:(complex)list->complex) (t:(complex)list)) [13]
        proof
          assume (t:(complex)list) = [] [14];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,12,14;
        ~((t:(complex)list) = [])
        ==> (complex_mul:complex->complex->complex) (b:complex)
            ((LAST:(complex)list->complex) (t:(complex)list)) =
            (complex_mul:complex->complex->complex) (b:complex)
            (if (F:bool)
             then (h:complex)
             else (LAST:(complex)list->complex) (t:(complex)list)) [15]
        proof
          assume ~((t:(complex)list) = []) [16];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,12,16;
        (if (t:(complex)list) = []
         then (complex_mul:complex->complex->complex) (b:complex)
              (h:complex)
         else (complex_mul:complex->complex->complex) (b:complex)
              ((LAST:(complex)list->complex) (t:(complex)list))) =
        (complex_mul:complex->complex->complex) (b:complex)
        (if (t:(complex)list) = []
         then (h:complex)
         else (LAST:(complex)list->complex) (t:(complex)list)) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,12,13,15;
        (if (poly_add:(complex)list->(complex)list->(complex)list)
            ((poly_cmul:complex->(complex)list->(complex)list)
             (a:complex)
            (t:(complex)list))
            ((CONS:complex->(complex)list->(complex)list)
             ((complex_mul:complex->complex->complex) (b:complex)
             (h:complex))
            ((poly_cmul:complex->(complex)list->(complex)list)
             (b:complex)
            (t:(complex)list))) =
            []
         then (complex_add:complex->complex->complex)
              ((complex_mul:complex->complex->complex) (a:complex)
              (h:complex))
              (x:complex)
         else (LAST:(complex)list->complex)
              ((poly_add:(complex)list->(complex)list->(complex)list)
               ((poly_cmul:complex->(complex)list->(complex)list)
                (a:complex)
               (t:(complex)list))
              ((CONS:complex->(complex)list->(complex)list)
               ((complex_mul:complex->complex->complex) (b:complex)
               (h:complex))
              ((poly_cmul:complex->(complex)list->(complex)list)
               (b:complex)
              (t:(complex)list))))) =
        (complex_mul:complex->complex->complex) (b:complex)
        (if (t:(complex)list) = []
         then (h:complex)
         else (LAST:(complex)list->complex) (t:(complex)list)) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,12,17;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),4,12,18;
    qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "~((poly_add:(complex)list->(complex)list->(complex)list)\n  ((poly_cmul:complex->(complex)list->(complex)list) (a:complex)\n  (t:(complex)list))\n  ((CONS:complex->(complex)list->(complex)list)\n   ((complex_mul:complex->complex->complex) (b:complex) (h:complex))\n  ((poly_cmul:complex->(complex)list->(complex)list) (b:complex)\n  (t:(complex)list))) =\n  [])")
  ASSUME_TAC),4,10,11;
    !(a:complex) (b:complex) (x:complex).
        (if (poly_add:(complex)list->(complex)list->(complex)list)
            ((poly_cmul:complex->(complex)list->(complex)list)
             (a:complex)
            (t:(complex)list))
            ((CONS:complex->(complex)list->(complex)list)
             ((complex_mul:complex->complex->complex) (b:complex)
             (h:complex))
            ((poly_cmul:complex->(complex)list->(complex)list)
             (b:complex)
            (t:(complex)list))) =
            []
         then (complex_add:complex->complex->complex)
              ((complex_mul:complex->complex->complex) (a:complex)
              (h:complex))
              (x:complex)
         else (LAST:(complex)list->complex)
              ((poly_add:(complex)list->(complex)list->(complex)list)
               ((poly_cmul:complex->(complex)list->(complex)list)
                (a:complex)
               (t:(complex)list))
              ((CONS:complex->(complex)list->(complex)list)
               ((complex_mul:complex->complex->complex) (b:complex)
               (h:complex))
              ((poly_cmul:complex->(complex)list->(complex)list)
               (b:complex)
              (t:(complex)list))))) =
        (complex_mul:complex->complex->complex) (b:complex)
        (if (t:(complex)list) = []
         then (h:complex)
         else (LAST:(complex)list->complex) (t:(complex)list)) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly_cmul; poly_add; LAST; HD; TL; NOT_CONS_NIL]),4,19;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LAST_LINEAR_MUL = Miz3_inline.prove
 (`!p. ~(p = []) ==> (LAST([a; Cx(&1)] ** p) = LAST p)`,
  ("@binding:Complex/cpoly.ml:798:4:LAST_LINEAR_MUL:0", {miz|parameter a be complex;
!(p:(complex)list).
    ~((p:(complex)list) = [])
    ==> (LAST:(complex)list->complex)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
        (p:(complex)list)) =
        (LAST:(complex)list->complex) (p:(complex)list) [1] by SIMP_TAC [poly_mul; NOT_CONS_NIL; LAST_LINEAR_MUL_LEMMA; COMPLEX_MUL_LID];
|miz}));;

let NORMAL_NORMALIZE = Miz3_inline.prove
 (`!p. ~(normalize p = []) ==> ~(LAST(normalize p) = Cx(&0))`,
  ("@binding:Complex/cpoly.ml:802:4:NORMAL_NORMALIZE:0", {miz|!(p:(complex)list).
    ~((normalize:(complex)list->(complex)list) (p:(complex)list) = [])
    ==> ~((LAST:(complex)list->complex)
          ((normalize:(complex)list->(complex)list) (p:(complex)list)) =
          (Cx:real->complex) ((real_of_num:num->real)0)) [1]
proof
  ~((normalize:(complex)list->(complex)list) [] = [])
  ==> ~((LAST:(complex)list->complex)
        ((normalize:(complex)list->(complex)list) []) =
        (Cx:real->complex) ((real_of_num:num->real)0)) [2]
    by REWRITE_TAC [normalize];
  !(h:complex) (t:(complex)list).
      (~((normalize:(complex)list->(complex)list) (t:(complex)list) =
         [])
       ==> ~((LAST:(complex)list->complex)
             ((normalize:(complex)list->(complex)list)
             (t:(complex)list)) =
             (Cx:real->complex) ((real_of_num:num->real)0)))
      ==> ~((normalize:(complex)list->(complex)list)
            ((CONS:complex->(complex)list->(complex)list) (h:complex)
            (t:(complex)list)) =
            [])
      ==> ~((LAST:(complex)list->complex)
            ((normalize:(complex)list->(complex)list)
            ((CONS:complex->(complex)list->(complex)list) (h:complex)
            (t:(complex)list))) =
            (Cx:real->complex) ((real_of_num:num->real)0)) [3]
  proof
    let h be complex;
    let t be (complex)list;
    assume ~((normalize:(complex)list->(complex)list) (t:(complex)list) =
             [])
           ==> ~((LAST:(complex)list->complex)
                 ((normalize:(complex)list->(complex)list)
                 (t:(complex)list)) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) [4];
    (normalize:(complex)list->(complex)list) (t:(complex)list) = []
    ==> (~((normalize:(complex)list->(complex)list) (t:(complex)list) =
           [])
         ==> ~((LAST:(complex)list->complex)
               ((normalize:(complex)list->(complex)list)
               (t:(complex)list)) =
               (Cx:real->complex) ((real_of_num:num->real)0)))
    ==> ~((if (normalize:(complex)list->(complex)list)
              (t:(complex)list) =
              []
           then if (h:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)
                then []
                else [(h:complex)]
           else (CONS:complex->(complex)list->(complex)list)
                (h:complex)
                ((normalize:(complex)list->(complex)list)
                (t:(complex)list))) =
          [])
    ==> ~((LAST:(complex)list->complex)
          (if (normalize:(complex)list->(complex)list)
              (t:(complex)list) =
              []
           then if (h:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)
                then []
                else [(h:complex)]
           else (CONS:complex->(complex)list->(complex)list)
                (h:complex)
                ((normalize:(complex)list->(complex)list)
                (t:(complex)list))) =
          (Cx:real->complex) ((real_of_num:num->real)0)) [5]
    proof
      assume (normalize:(complex)list->(complex)list) (t:(complex)list) =
             [] [6];
      ((((==>) :bool->bool->bool)
        ((((=) :complex->complex->bool) (h :complex))
         ((Cx :real->complex)
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))
       ((((==>) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :(complex)list->(complex)list->bool)
            (NIL :(complex)list)) (NIL :(complex)list))))
        (((~) :bool->bool)
         ((((=) :complex->complex->bool)
           ((LAST :(complex)list->complex) (NIL :(complex)list)))
          ((Cx :real->complex)
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))) [7]
      proof
        assume (h:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0) [8];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LAST]),6,8;
      ~((h:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
      ==> ~([(h:complex)] = [])
      ==> ~((LAST:(complex)list->complex) [(h:complex)] =
            (Cx:real->complex) ((real_of_num:num->real)0)) [9]
      proof
        assume ~((h:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) [10];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LAST]),6,10;
      ~((if (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
         then []
         else [(h:complex)]) =
        [])
      ==> ~((LAST:(complex)list->complex)
            (if (h:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0)
             then []
             else [(h:complex)]) =
            (Cx:real->complex) ((real_of_num:num->real)0)) [11]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),6,7,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LAST; NOT_CONS_NIL]),6,11;
    ~((normalize:(complex)list->(complex)list) (t:(complex)list) = [])
    ==> (~((normalize:(complex)list->(complex)list) (t:(complex)list) =
           [])
         ==> ~((LAST:(complex)list->complex)
               ((normalize:(complex)list->(complex)list)
               (t:(complex)list)) =
               (Cx:real->complex) ((real_of_num:num->real)0)))
    ==> ~((if (normalize:(complex)list->(complex)list)
              (t:(complex)list) =
              []
           then if (h:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)
                then []
                else [(h:complex)]
           else (CONS:complex->(complex)list->(complex)list)
                (h:complex)
                ((normalize:(complex)list->(complex)list)
                (t:(complex)list))) =
          [])
    ==> ~((LAST:(complex)list->complex)
          (if (normalize:(complex)list->(complex)list)
              (t:(complex)list) =
              []
           then if (h:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)
                then []
                else [(h:complex)]
           else (CONS:complex->(complex)list->(complex)list)
                (h:complex)
                ((normalize:(complex)list->(complex)list)
                (t:(complex)list))) =
          (Cx:real->complex) ((real_of_num:num->real)0)) [12]
    proof
      assume ~((normalize:(complex)list->(complex)list)
               (t:(complex)list) =
               []) [13];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LAST; NOT_CONS_NIL]),13;
    (~((normalize:(complex)list->(complex)list) (t:(complex)list) = [])
     ==> ~((LAST:(complex)list->complex)
           ((normalize:(complex)list->(complex)list) (t:(complex)list)) =
           (Cx:real->complex) ((real_of_num:num->real)0)))
    ==> ~((if (normalize:(complex)list->(complex)list)
              (t:(complex)list) =
              []
           then if (h:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)
                then []
                else [(h:complex)]
           else (CONS:complex->(complex)list->(complex)list)
                (h:complex)
                ((normalize:(complex)list->(complex)list)
                (t:(complex)list))) =
          [])
    ==> ~((LAST:(complex)list->complex)
          (if (normalize:(complex)list->(complex)list)
              (t:(complex)list) =
              []
           then if (h:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)
                then []
                else [(h:complex)]
           else (CONS:complex->(complex)list->(complex)list)
                (h:complex)
                ((normalize:(complex)list->(complex)list)
                (t:(complex)list))) =
          (Cx:real->complex) ((real_of_num:num->real)0)) [14]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "normalize t = []")),5,12;
    ~((if (normalize:(complex)list->(complex)list) (t:(complex)list) =
          []
       then if (h:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)
            then []
            else [(h:complex)]
       else (CONS:complex->(complex)list->(complex)list) (h:complex)
            ((normalize:(complex)list->(complex)list)
            (t:(complex)list))) =
      [])
    ==> ~((LAST:(complex)list->complex)
          (if (normalize:(complex)list->(complex)list)
              (t:(complex)list) =
              []
           then if (h:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)
                then []
                else [(h:complex)]
           else (CONS:complex->(complex)list->(complex)list)
                (h:complex)
                ((normalize:(complex)list->(complex)list)
                (t:(complex)list))) =
          (Cx:real->complex) ((real_of_num:num->real)0)) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,14;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [normalize]),4,15;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LINEAR_MUL_DEGREE = Miz3_inline.prove
 (`!p a. ~(poly p = poly []) ==> (degree([a; Cx(&1)] ** p) = degree(p) + 1)`,
  ("@binding:Complex/cpoly.ml:809:4:LINEAR_MUL_DEGREE:0", {miz|!(p:(complex)list) (a:complex).
    ~((poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) [])
    ==> (degree:(complex)list->num)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
        (p:(complex)list)) =
        (degree:(complex)list->num) (p:(complex)list) + 1 [1]
proof
  !(a:complex) (p:(complex)list).
      ~((poly:(complex)list->complex->complex) (p:(complex)list) =
        (poly:(complex)list->complex->complex) [])
      ==> (degree:(complex)list->num)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
          (p:(complex)list)) =
          (degree:(complex)list->num) (p:(complex)list) + 1 [2]
  proof
    let a be complex;
    let p be (complex)list;
    assume ~((poly:(complex)list->complex->complex) (p:(complex)list) =
             (poly:(complex)list->complex->complex) []) [3];
    ~((normalize:(complex)list->(complex)list) (p:(complex)list) = [])
    ==> (degree:(complex)list->num)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
        ((normalize:(complex)list->(complex)list) (p:(complex)list))) =
        (degree:(complex)list->num)
        ((normalize:(complex)list->(complex)list) (p:(complex)list)) +
        1 [4]
    proof
      assume ~((normalize:(complex)list->(complex)list)
               (p:(complex)list) =
               []) [5];
      ~((LAST:(complex)list->complex)
        ((normalize:(complex)list->(complex)list) (p:(complex)list)) =
        (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (LAST:(complex)list->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
          ((normalize:(complex)list->(complex)list) (p:(complex)list))) =
          (LAST:(complex)list->complex)
          ((normalize:(complex)list->(complex)list) (p:(complex)list))
      ==> (LENGTH:(complex)list->num)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
          ((normalize:(complex)list->(complex)list) (p:(complex)list))) -
          1 =
          (LENGTH:(complex)list->num)
          ((normalize:(complex)list->(complex)list) (p:(complex)list)) -
          1 +
          1 [6]
      proof
        assume ~((LAST:(complex)list->complex)
                 ((normalize:(complex)list->(complex)list)
                 (p:(complex)list)) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) [7];
        assume (LAST:(complex)list->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                [(a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               ((normalize:(complex)list->(complex)list)
               (p:(complex)list))) =
               (LAST:(complex)list->complex)
               ((normalize:(complex)list->(complex)list)
               (p:(complex)list)) [8];
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :(complex)list->(complex)list->bool)
             (NIL :(complex)list)) (NIL :(complex)list))))
         ((((=) :num->num->bool)
           ((((-) :num->num->num)
             ((SUC :num->num)
              ((LENGTH :(complex)list->num) (NIL :(complex)list))))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((((+) :num->num->num)
            ((((-) :num->num->num)
              ((LENGTH :(complex)list->num) (NIL :(complex)list)))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [NOT_CONS_NIL; LENGTH]),3,8,7;
        !(h:complex) (t:(complex)list).
            (~((t:(complex)list) = [])
             ==> (SUC:num->num)
                 ((LENGTH:(complex)list->num) (t:(complex)list)) -
                 1 =
                 (LENGTH:(complex)list->num) (t:(complex)list) - 1 + 1)
            ==> ~((CONS:complex->(complex)list->(complex)list)
                  (h:complex)
                  (t:(complex)list) =
                  [])
            ==> (SUC:num->num)
                ((LENGTH:(complex)list->num)
                ((CONS:complex->(complex)list->(complex)list)
                 (h:complex)
                (t:(complex)list))) -
                1 =
                (LENGTH:(complex)list->num)
                ((CONS:complex->(complex)list->(complex)list)
                 (h:complex)
                (t:(complex)list)) -
                1 +
                1 [10]
        proof
          let h be complex;
          let t be (complex)list;
          assume ~((t:(complex)list) = [])
                 ==> (SUC:num->num)
                   ((LENGTH:(complex)list->num) (t:(complex)list)) -
                   1 =
                   (LENGTH:(complex)list->num) (t:(complex)list) - 1 +
                   1 [11];
          (SUC:num->num)
          ((SUC:num->num)
          ((LENGTH:(complex)list->num) (t:(complex)list))) -
          1 =
          (SUC:num->num)
          ((LENGTH:(complex)list->num) (t:(complex)list)) -
          1 +
          1 [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),3,8,7,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_CONS_NIL; LENGTH]),3,8,7,11,12;
        !(p:(complex)list).
            ~((p:(complex)list) = [])
            ==> (SUC:num->num)
                ((LENGTH:(complex)list->num) (p:(complex)list)) -
                1 =
                (LENGTH:(complex)list->num) (p:(complex)list) - 1 + 1 [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),3,8,7,9,10;
        ~((normalize:(complex)list->(complex)list) (p:(complex)list) =
          [])
        ==> (SUC:num->num)
            ((LENGTH:(complex)list->num)
            ((normalize:(complex)list->(complex)list)
            (p:(complex)list))) -
            1 =
            (LENGTH:(complex)list->num)
            ((normalize:(complex)list->(complex)list)
            (p:(complex)list)) -
            1 +
            1 [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "normalize p"), (parse_term "p:complex list"))),3,8,7,13;
        (SUC:num->num)
        ((LENGTH:(complex)list->num)
        ((normalize:(complex)list->(complex)list) (p:(complex)list))) -
        1 =
        (LENGTH:(complex)list->num)
        ((normalize:(complex)list->(complex)list) (p:(complex)list)) -
        1 +
        1 [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(normalize p = [])")),3,5,8,7,14;
        (LENGTH:(complex)list->num)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         [(complex_neg:complex->complex)
          ((complex_neg:complex->complex) (a:complex));
          (Cx:real->complex) ((real_of_num:num->real)1)]
        ((normalize:(complex)list->(complex)list) (p:(complex)list))) -
        1 =
        (LENGTH:(complex)list->num)
        ((normalize:(complex)list->(complex)list) (p:(complex)list)) -
        1 +
        1 [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [POLY_LENGTH_MUL]),3,5,8,7,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SUBST1_TAC (SYM (SPEC (parse_term "a:complex") COMPLEX_NEG_NEG))),3,5,8,7,16;
      (LAST:(complex)list->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
      ((normalize:(complex)list->(complex)list) (p:(complex)list))) =
      (LAST:(complex)list->complex)
      ((normalize:(complex)list->(complex)list) (p:(complex)list))
      ==> ~((LAST:(complex)list->complex)
            ((normalize:(complex)list->(complex)list)
            (p:(complex)list)) =
            (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (LENGTH:(complex)list->num)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
          ((normalize:(complex)list->(complex)list) (p:(complex)list))) -
          1 =
          (LENGTH:(complex)list->num)
          ((normalize:(complex)list->(complex)list) (p:(complex)list)) -
          1 +
          1 [17]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),3,5,6;
      (LAST:(complex)list->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
      ((normalize:(complex)list->(complex)list) (p:(complex)list))) =
      (LAST:(complex)list->complex)
      ((normalize:(complex)list->(complex)list) (p:(complex)list))
      ==> ~((LAST:(complex)list->complex)
            ((normalize:(complex)list->(complex)list)
            (p:(complex)list)) =
            (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (degree:(complex)list->num)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
          ((normalize:(complex)list->(complex)list) (p:(complex)list))) =
          (degree:(complex)list->num)
          ((normalize:(complex)list->(complex)list) (p:(complex)list)) +
          1 [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [NORMAL_DEGREE]),3,5,17;
      ~((LAST:(complex)list->complex)
        ((normalize:(complex)list->(complex)list) (p:(complex)list)) =
        (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (degree:(complex)list->num)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
          ((normalize:(complex)list->(complex)list) (p:(complex)list))) =
          (degree:(complex)list->num)
          ((normalize:(complex)list->(complex)list) (p:(complex)list)) +
          1 [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP LAST_LINEAR_MUL))),3,5,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP NORMAL_NORMALIZE))),3,5,19;
    (degree:(complex)list->num)
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
    ((normalize:(complex)list->(complex)list) (p:(complex)list))) =
    (degree:(complex)list->num)
    ((normalize:(complex)list->(complex)list) (p:(complex)list)) +
    1 [20]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ASSUME_TAC (GEN_REWRITE_RULE RAND_CONV [POLY_NORMALIZE_ZERO]))),3,4;
    (poly:(complex)list->complex->complex)
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
    ((normalize:(complex)list->(complex)list) (p:(complex)list))) =
    (poly:(complex)list->complex->complex)
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
    (p:(complex)list)) [21]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; POLY_NORMALIZE]),3;
    (degree:(complex)list->num)
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
    ((normalize:(complex)list->(complex)list) (p:(complex)list))) =
    (degree:(complex)list->num)
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
    (p:(complex)list)) [22]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DEGREE_WELLDEF),3,21;
    (poly:(complex)list->complex->complex)
    ((normalize:(complex)list->(complex)list) (p:(complex)list)) =
    (poly:(complex)list->complex->complex) (p:(complex)list) [23]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; POLY_NORMALIZE]),3;
    (degree:(complex)list->num)
    ((normalize:(complex)list->(complex)list) (p:(complex)list)) =
    (degree:(complex)list->num) (p:(complex)list) [24]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DEGREE_WELLDEF),3,23;
    (degree:(complex)list->num)
    ((normalize:(complex)list->(complex)list) (p:(complex)list)) +
    1 =
    (degree:(complex)list->num) (p:(complex)list) + 1 [25]
      by MIZ3_HOL_BRANCHES [""] 1 (TRY (then_ AP_THM_TAC AP_TERM_TAC)),3,24;
    ((degree:(complex)list->num)
     ((poly_mul:(complex)list->(complex)list->(complex)list)
      [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
     ((normalize:(complex)list->(complex)list) (p:(complex)list))) =
     (degree:(complex)list->num)
     ((normalize:(complex)list->(complex)list) (p:(complex)list)) +
     1) =
    (degree:(complex)list->num)
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
    (p:(complex)list)) =
    (degree:(complex)list->num) (p:(complex)list) + 1 [26]
      by MIZ3_HOL_BRANCHES [""] 2 (BINOP_TAC),3,22,25;
    (degree:(complex)list->num)
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
    ((normalize:(complex)list->(complex)list) (p:(complex)list))) =
    (degree:(complex)list->num)
    ((normalize:(complex)list->(complex)list) (p:(complex)list)) +
    1
    ==> (degree:(complex)list->num)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
        (p:(complex)list)) =
        (degree:(complex)list->num) (p:(complex)list) + 1 [27]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_IMP),3,26;
  qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "(degree:(complex)list->num)\n((poly_mul:(complex)list->(complex)list->(complex)list)\n [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]\n((normalize:(complex)list->(complex)list) (p:(complex)list))) =\n(degree:(complex)list->num)\n((normalize:(complex)list->(complex)list) (p:(complex)list)) +\n1")
  MP_TAC),3,20,27;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let LINEAR_POW_MUL_DEGREE = Miz3_inline.prove
 (`!n a p. degree([a; Cx(&1)] exp n ** p) =
                if poly p = poly [] then 0 else degree p + n`,
  ("@binding:Complex/cpoly.ml:828:4:LINEAR_POW_MUL_DEGREE:0", {miz|!(n:num) (a:complex) (p:(complex)list).
    (degree:(complex)list->num)
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     ((poly_exp:(complex)list->num->(complex)list)
      [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
     (n:num))
    (p:(complex)list)) =
    (if (poly:(complex)list->complex->complex) (p:(complex)list) =
        (poly:(complex)list->complex->complex) []
     then 0
     else (degree:(complex)list->num) (p:(complex)list) + (n:num)) [1]
proof
  !(p:(complex)list).
      (degree:(complex)list->num)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       [(Cx:real->complex) ((real_of_num:num->real)1)]
      (p:(complex)list)) =
      (if (poly:(complex)list->complex->complex) (p:(complex)list) =
          (poly:(complex)list->complex->complex) []
       then 0
       else (degree:(complex)list->num) (p:(complex)list) + 0) [2]
  proof
    let p be (complex)list;
    (poly:(complex)list->complex->complex) (p:(complex)list) =
    (poly:(complex)list->complex->complex) []
    ==> (degree:(complex)list->num)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         [(Cx:real->complex) ((real_of_num:num->real)1)]
        (p:(complex)list)) =
        0 [3]
    proof
      assume (poly:(complex)list->complex->complex) (p:(complex)list) =
             (poly:(complex)list->complex->complex) [] [4];
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       [(Cx:real->complex) ((real_of_num:num->real)1)]
      (p:(complex)list)) =
      (poly:(complex)list->complex->complex) (p:(complex)list) [5] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC
  [FUN_EQ_THM;
  POLY_MUL;
  poly;
  COMPLEX_MUL_RZERO;
  COMPLEX_ADD_RID;
  COMPLEX_MUL_LID]),4;
      (degree:(complex)list->num)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       [(Cx:real->complex) ((real_of_num:num->real)1)]
      (p:(complex)list)) =
      (degree:(complex)list->num) (p:(complex)list) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DEGREE_WELLDEF),4,5;
      (degree:(complex)list->num) (p:(complex)list) =
      (degree:(complex)list->num) [] [7]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DEGREE_WELLDEF),4,4;
      (degree:(complex)list->num) [] = 0 [8]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [degree; LENGTH; normalize; ARITH]),4;
      (degree:(complex)list->num) (p:(complex)list) =
      (degree:(complex)list->num) [] /\
      (degree:(complex)list->num) [] = 0 [9]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,7,8;
      ?(y:num).
          (degree:(complex)list->num) (p:(complex)list) = (y:num) /\
          (y:num) = 0 [10]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "degree []")),4,9;
      (degree:(complex)list->num) (p:(complex)list) = 0 [11]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_TRANS),4,10;
      (degree:(complex)list->num)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       [(Cx:real->complex) ((real_of_num:num->real)1)]
      (p:(complex)list)) =
      (degree:(complex)list->num) (p:(complex)list) /\
      (degree:(complex)list->num) (p:(complex)list) = 0 [12]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,6,11;
      ?(y:num).
          (degree:(complex)list->num)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           [(Cx:real->complex) ((real_of_num:num->real)1)]
          (p:(complex)list)) =
          (y:num) /\
          (y:num) = 0 [13]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "degree(p)")),4,12;
      (degree:(complex)list->num)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       [(Cx:real->complex) ((real_of_num:num->real)1)]
      (p:(complex)list)) =
      0 [14] by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_TRANS),4,13;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,14;
    ~((poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) [])
    ==> (degree:(complex)list->num)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         [(Cx:real->complex) ((real_of_num:num->real)1)]
        (p:(complex)list)) =
        (degree:(complex)list->num) (p:(complex)list) + 0 [15]
    proof
      assume ~((poly:(complex)list->complex->complex) (p:(complex)list) =
               (poly:(complex)list->complex->complex) []) [16];
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       [(Cx:real->complex) ((real_of_num:num->real)1)]
      (p:(complex)list)) =
      (poly:(complex)list->complex->complex) (p:(complex)list) [17] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC
  [FUN_EQ_THM;
  POLY_MUL;
  poly;
  COMPLEX_MUL_RZERO;
  COMPLEX_ADD_RID;
  COMPLEX_MUL_LID]),16;
      (degree:(complex)list->num)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       [(Cx:real->complex) ((real_of_num:num->real)1)]
      (p:(complex)list)) =
      (degree:(complex)list->num) (p:(complex)list) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DEGREE_WELLDEF),16,17;
      (degree:(complex)list->num)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       [(Cx:real->complex) ((real_of_num:num->real)1)]
      (p:(complex)list)) =
      (degree:(complex)list->num) (p:(complex)list) + 0 [19]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES]),16,18;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),16,19;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,15;
  !(a:complex) (p:(complex)list).
      (degree:(complex)list->num)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       ((poly_exp:(complex)list->num->(complex)list)
        [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
       0)
      (p:(complex)list)) =
      (if (poly:(complex)list->complex->complex) (p:(complex)list) =
          (poly:(complex)list->complex->complex) []
       then 0
       else (degree:(complex)list->num) (p:(complex)list) + 0) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly_exp]),2;
  !(n:num).
      (!(a:complex) (p:(complex)list).
           (degree:(complex)list->num)
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            ((poly_exp:(complex)list->num->(complex)list)
             [(a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            (n:num))
           (p:(complex)list)) =
           (if (poly:(complex)list->complex->complex) (p:(complex)list) =
               (poly:(complex)list->complex->complex) []
            then 0
            else (degree:(complex)list->num) (p:(complex)list) +
                 (n:num)))
      ==> (!(a:complex) (p:(complex)list).
               (degree:(complex)list->num)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                ((poly_exp:(complex)list->num->(complex)list)
                 [(a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                ((SUC:num->num) (n:num)))
               (p:(complex)list)) =
               (if (poly:(complex)list->complex->complex)
                   (p:(complex)list) =
                   (poly:(complex)list->complex->complex) []
                then 0
                else (degree:(complex)list->num) (p:(complex)list) +
                     (SUC:num->num) (n:num))) [21]
  proof
    let n be num;
    assume !(a:complex) (p:(complex)list).
               (degree:(complex)list->num)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                ((poly_exp:(complex)list->num->(complex)list)
                 [(a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                (n:num))
               (p:(complex)list)) =
               (if (poly:(complex)list->complex->complex)
                   (p:(complex)list) =
                   (poly:(complex)list->complex->complex) []
                then 0
                else (degree:(complex)list->num) (p:(complex)list) +
                     (n:num)) [22];
    !(a:complex) (p:(complex)list).
        (degree:(complex)list->num)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         ((poly_mul:(complex)list->(complex)list->(complex)list)
          [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
         ((poly_exp:(complex)list->num->(complex)list)
          [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
         (n:num)))
        (p:(complex)list)) =
        (if (poly:(complex)list->complex->complex) (p:(complex)list) =
            (poly:(complex)list->complex->complex) []
         then 0
         else (degree:(complex)list->num) (p:(complex)list) +
              (SUC:num->num) (n:num)) [23]
    proof
      let a be complex;
      let p be (complex)list;
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       ((poly_mul:(complex)list->(complex)list->(complex)list)
        [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
       ((poly_exp:(complex)list->num->(complex)list)
        [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
       (n:num)))
      (p:(complex)list)) =
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       ((poly_exp:(complex)list->num->(complex)list)
        [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
       (n:num))
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
      (p:(complex)list))) [24]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; COMPLEX_MUL_AC]),22;
      (degree:(complex)list->num)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       ((poly_mul:(complex)list->(complex)list->(complex)list)
        [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
       ((poly_exp:(complex)list->num->(complex)list)
        [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
       (n:num)))
      (p:(complex)list)) =
      (degree:(complex)list->num)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       ((poly_exp:(complex)list->num->(complex)list)
        [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
       (n:num))
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
      (p:(complex)list))) [25]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DEGREE_WELLDEF),22,24;
      (poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) []
      ==> (if (poly:(complex)list->complex->complex)
              [(a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)] =
              (poly:(complex)list->complex->complex) [] \/
              (poly:(complex)list->complex->complex) (p:(complex)list) =
              (poly:(complex)list->complex->complex) []
           then 0
           else (degree:(complex)list->num)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 [(a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                (p:(complex)list)) +
                (n:num)) =
          (if (poly:(complex)list->complex->complex) (p:(complex)list) =
              (poly:(complex)list->complex->complex) []
           then 0
           else (degree:(complex)list->num) (p:(complex)list) +
                (SUC:num->num) (n:num)) [26]
      proof
        assume (poly:(complex)list->complex->complex) (p:(complex)list) =
               (poly:(complex)list->complex->complex) [] [27];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),22,27;
      ~((poly:(complex)list->complex->complex) (p:(complex)list) =
        (poly:(complex)list->complex->complex) [])
      ==> (if (poly:(complex)list->complex->complex)
              [(a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)] =
              (poly:(complex)list->complex->complex) [] \/
              (poly:(complex)list->complex->complex) (p:(complex)list) =
              (poly:(complex)list->complex->complex) []
           then 0
           else (degree:(complex)list->num)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 [(a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                (p:(complex)list)) +
                (n:num)) =
          (if (poly:(complex)list->complex->complex) (p:(complex)list) =
              (poly:(complex)list->complex->complex) []
           then 0
           else (degree:(complex)list->num) (p:(complex)list) +
                (SUC:num->num) (n:num)) [28]
      proof
        assume ~((poly:(complex)list->complex->complex)
                 (p:(complex)list) =
                 (poly:(complex)list->complex->complex) []) [29];
        ~((normalize:(complex)list->(complex)list)
          [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)] =
          (normalize:(complex)list->(complex)list) []) [30]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [normalize; CX_INJ; REAL_OF_NUM_EQ; ARITH; NOT_CONS_NIL]),22,29;
        ~((poly:(complex)list->complex->complex)
          [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)] =
          (poly:(complex)list->complex->complex) []) [31]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [POLY_NORMALIZE_EQ]),22,29,30;
        (if (poly:(complex)list->complex->complex)
            [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)] =
            (poly:(complex)list->complex->complex) []
         then 0
         else ((degree:(complex)list->num) (p:(complex)list) + 1) +
              (n:num)) =
        (degree:(complex)list->num) (p:(complex)list) +
        (SUC:num->num) (n:num) [32] by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBGOAL_THEN (parse_term "~(poly [a; Cx (&1)] = poly [])")
  (fun th -> then_ (REWRITE_TAC [th]) ARITH_TAC)),22,29,31;
        (if (poly:(complex)list->complex->complex)
            [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)] =
            (poly:(complex)list->complex->complex) []
         then 0
         else (degree:(complex)list->num)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               [(a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              (p:(complex)list)) +
              (n:num)) =
        (degree:(complex)list->num) (p:(complex)list) +
        (SUC:num->num) (n:num) [33]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LINEAR_MUL_DEGREE]),22,29,32;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),22,29,33;
      (if (poly:(complex)list->complex->complex)
          [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)] =
          (poly:(complex)list->complex->complex) [] \/
          (poly:(complex)list->complex->complex) (p:(complex)list) =
          (poly:(complex)list->complex->complex) []
       then 0
       else (degree:(complex)list->num)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             [(a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            (p:(complex)list)) +
            (n:num)) =
      (if (poly:(complex)list->complex->complex) (p:(complex)list) =
          (poly:(complex)list->complex->complex) []
       then 0
       else (degree:(complex)list->num) (p:(complex)list) +
            (SUC:num->num) (n:num)) [34]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "poly p = poly []")),22,26,28;
      (degree:(complex)list->num)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       ((poly_exp:(complex)list->num->(complex)list)
        [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
       (n:num))
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
      (p:(complex)list))) =
      (if (poly:(complex)list->complex->complex) (p:(complex)list) =
          (poly:(complex)list->complex->complex) []
       then 0
       else (degree:(complex)list->num) (p:(complex)list) +
            (SUC:num->num) (n:num)) [35]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [POLY_ENTIRE]),22,34;
      (degree:(complex)list->num)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       ((poly_mul:(complex)list->(complex)list->(complex)list)
        [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
       ((poly_exp:(complex)list->num->(complex)list)
        [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
       (n:num)))
      (p:(complex)list)) =
      (degree:(complex)list->num)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       ((poly_exp:(complex)list->num->(complex)list)
        [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
       (n:num))
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
      (p:(complex)list))) /\
      (degree:(complex)list->num)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       ((poly_exp:(complex)list->num->(complex)list)
        [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
       (n:num))
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
      (p:(complex)list))) =
      (if (poly:(complex)list->complex->complex) (p:(complex)list) =
          (poly:(complex)list->complex->complex) []
       then 0
       else (degree:(complex)list->num) (p:(complex)list) +
            (SUC:num->num) (n:num)) [36]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),22,25,35;
      ?(y:num).
          (degree:(complex)list->num)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
           ((poly_exp:(complex)list->num->(complex)list)
            [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]
           (n:num)))
          (p:(complex)list)) =
          (y:num) /\
          (y:num) =
          (if (poly:(complex)list->complex->complex) (p:(complex)list) =
              (poly:(complex)list->complex->complex) []
           then 0
           else (degree:(complex)list->num) (p:(complex)list) +
                (SUC:num->num) (n:num)) [37]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "(degree:(complex)list->num)\n((poly_mul:(complex)list->(complex)list->(complex)list)\n ((poly_exp:(complex)list->num->(complex)list)\n  [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]\n (n:num))\n((poly_mul:(complex)list->(complex)list->(complex)list)\n [(a:complex); (Cx:real->complex) ((real_of_num:num->real)1)]\n(p:(complex)list)))")),22,36;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_TRANS),22,37;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly_exp]),22,23;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),20,21;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show that the order of a root (or nonroot!) is bounded by degree.         *)
(* ------------------------------------------------------------------------- *)

let ORDER_DEGREE = Miz3_inline.prove
 (`!a p. ~(poly p = poly []) ==> order a p <= degree p`,
  ("@binding:Complex/cpoly.ml:861:4:ORDER_DEGREE:0", {miz|!(a:complex) (p:(complex)list).
    ~((poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex) [])
    ==> (order:complex->(complex)list->num) (a:complex)
        (p:(complex)list) <=
        (degree:(complex)list->num) (p:(complex)list) [1]
proof
  let a be complex;
  let p be (complex)list;
  assume ~((poly:(complex)list->complex->complex) (p:(complex)list) =
           (poly:(complex)list->complex->complex) []) [2];
  !(q:(complex)list).
      (poly:(complex)list->complex->complex) (p:(complex)list) =
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       ((poly_exp:(complex)list->num->(complex)list)
        [(complex_neg:complex->complex) (a:complex);
         (Cx:real->complex) ((real_of_num:num->real)1)]
       ((order:complex->(complex)list->num) (a:complex)
       (p:(complex)list)))
      (q:(complex)list))
      ==> (order:complex->(complex)list->num) (a:complex)
          (p:(complex)list) <=
          (degree:(complex)list->num) (p:(complex)list) [3]
  proof
    let q be (complex)list;
    assume (poly:(complex)list->complex->complex) (p:(complex)list) =
           (poly:(complex)list->complex->complex)
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            ((poly_exp:(complex)list->num->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            ((order:complex->(complex)list->num) (a:complex)
            (p:(complex)list)))
           (q:(complex)list)) [4];
    (poly:(complex)list->complex->complex) (q:(complex)list) =
    (poly:(complex)list->complex->complex) []
    ==> (!(x:complex).
             (poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex) =
             (poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              ((poly_exp:(complex)list->num->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              ((order:complex->(complex)list->num) (a:complex)
              (p:(complex)list)))
             (q:(complex)list))
             (x:complex))
    ==> (order:complex->(complex)list->num) (a:complex)
        (p:(complex)list) <=
        0 [5]
    proof
      assume (poly:(complex)list->complex->complex) (q:(complex)list) =
             (poly:(complex)list->complex->complex) [] [6];
      ~((poly:(complex)list->complex->complex) (p:(complex)list) =
        (poly:(complex)list->complex->complex) [])
      ==> (!(x:complex).
               (poly:(complex)list->complex->complex) (p:(complex)list)
               (x:complex) =
               (complex_mul:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                ((poly_exp:(complex)list->num->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                ((order:complex->(complex)list->num) (a:complex)
                (p:(complex)list)))
               (x:complex))
               ((poly:(complex)list->complex->complex) [] (x:complex)))
      ==> (order:complex->(complex)list->num) (a:complex)
          (p:(complex)list) <=
          0 [7]
        by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [FUN_EQ_THM; POLY_MUL; poly; COMPLEX_MUL_RZERO]),6;
      (!(x:complex).
           (poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex) =
           (complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex)
            ((poly_exp:(complex)list->num->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            ((order:complex->(complex)list->num) (a:complex)
            (p:(complex)list)))
           (x:complex))
           ((poly:(complex)list->complex->complex) [] (x:complex)))
      ==> (order:complex->(complex)list->num) (a:complex)
          (p:(complex)list) <=
          0 [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~(poly p = poly [])")),2,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [POLY_MUL]),2,6,8;
    ~((poly:(complex)list->complex->complex) (q:(complex)list) =
      (poly:(complex)list->complex->complex) [])
    ==> (!(x:complex).
             (poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex) =
             (poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              ((poly_exp:(complex)list->num->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              ((order:complex->(complex)list->num) (a:complex)
              (p:(complex)list)))
             (q:(complex)list))
             (x:complex))
    ==> (order:complex->(complex)list->num) (a:complex)
        (p:(complex)list) <=
        (degree:(complex)list->num) (q:(complex)list) +
        (order:complex->(complex)list->num) (a:complex)
        (p:(complex)list) [9]
    proof
      assume ~((poly:(complex)list->complex->complex) (q:(complex)list) =
             (poly:(complex)list->complex->complex) []) [10];
      (!(x:complex).
           (poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex) =
           (complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex)
            ((poly_exp:(complex)list->num->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            ((order:complex->(complex)list->num) (a:complex)
            (p:(complex)list)))
           (x:complex))
           ((poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex)))
      ==> (order:complex->(complex)list->num) (a:complex)
          (p:(complex)list) <=
          (degree:(complex)list->num) (q:(complex)list) +
          (order:complex->(complex)list->num) (a:complex)
          (p:(complex)list) [11]
      proof
        assume !(x:complex).
                   (poly:(complex)list->complex->complex)
                   (p:(complex)list)
                   (x:complex) =
                   (complex_mul:complex->complex->complex)
                   ((poly:(complex)list->complex->complex)
                    ((poly_exp:(complex)list->num->(complex)list)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    ((order:complex->(complex)list->num) (a:complex)
                    (p:(complex)list)))
                   (x:complex))
                   ((poly:(complex)list->complex->complex)
                    (q:(complex)list)
                   (x:complex)) [12];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),2,10,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [POLY_MUL]),2,10,11;
    (!(x:complex).
         (poly:(complex)list->complex->complex) (p:(complex)list)
         (x:complex) =
         (poly:(complex)list->complex->complex)
         ((poly_mul:(complex)list->(complex)list->(complex)list)
          ((poly_exp:(complex)list->num->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          ((order:complex->(complex)list->num) (a:complex)
          (p:(complex)list)))
         (q:(complex)list))
         (x:complex))
    ==> (order:complex->(complex)list->num) (a:complex)
        (p:(complex)list) <=
        (if (poly:(complex)list->complex->complex) (q:(complex)list) =
            (poly:(complex)list->complex->complex) []
         then 0
         else (degree:(complex)list->num) (q:(complex)list) +
              (order:complex->(complex)list->num) (a:complex)
              (p:(complex)list)) [13]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),2,5,9;
    (order:complex->(complex)list->num) (a:complex) (p:(complex)list) <=
    (if (poly:(complex)list->complex->complex) (q:(complex)list) =
        (poly:(complex)list->complex->complex) []
     then 0
     else (degree:(complex)list->num) (q:(complex)list) +
          (order:complex->(complex)list->num) (a:complex)
          (p:(complex)list)) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [FUN_EQ_THM]))),2,4,13;
    (order:complex->(complex)list->num) (a:complex) (p:(complex)list) <=
    (degree:(complex)list->num)
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     ((poly_exp:(complex)list->num->(complex)list)
      [(complex_neg:complex->complex) (a:complex);
       (Cx:real->complex) ((real_of_num:num->real)1)]
     ((order:complex->(complex)list->num) (a:complex)
     (p:(complex)list)))
    (q:(complex)list)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LINEAR_POW_MUL_DEGREE]),2,4,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (MATCH_MP DEGREE_WELLDEF))),2,4,15;
  (?(q:(complex)list).
       (poly:(complex)list->complex->complex) (p:(complex)list) =
       (poly:(complex)list->complex->complex)
       ((poly_mul:(complex)list->(complex)list->(complex)list)
        ((poly_exp:(complex)list->num->(complex)list)
         [(complex_neg:complex->complex) (a:complex);
          (Cx:real->complex) ((real_of_num:num->real)1)]
        ((order:complex->(complex)list->num) (a:complex)
        (p:(complex)list)))
       (q:(complex)list)))
  ==> (order:complex->(complex)list->num) (a:complex) (p:(complex)list) <=
      (degree:(complex)list->num) (p:(complex)list) [16]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:complex list") ASSUME_TAC)),2,3;
  (poly_divides:(complex)list->(complex)list->bool)
  ((poly_exp:(complex)list->num->(complex)list)
   [(complex_neg:complex->complex) (a:complex);
    (Cx:real->complex) ((real_of_num:num->real)1)]
  ((order:complex->(complex)list->num) (a:complex) (p:(complex)list)))
  (p:(complex)list) /\
  ~(poly_divides:(complex)list->(complex)list->bool)
   ((poly_exp:(complex)list->num->(complex)list)
    [(complex_neg:complex->complex) (a:complex);
     (Cx:real->complex) ((real_of_num:num->real)1)]
   ((SUC:num->num)
   ((order:complex->(complex)list->num) (a:complex) (p:(complex)list))))
   (p:(complex)list)
  ==> (order:complex->(complex)list->num) (a:complex) (p:(complex)list) <=
      (degree:(complex)list->num) (p:(complex)list) [17]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) ((o) MP_TAC (REWRITE_RULE [divides])) CONJUNCT1)),2,16;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "a:complex"))) (MATCH_MP ORDER_THM))),2,17;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Tidier versions of finiteness of roots.                                   *)
(* ------------------------------------------------------------------------- *)

let POLY_ROOTS_FINITE_SET = Miz3_inline.prove
 (`!p. ~(poly p = poly []) ==> FINITE { x | poly p x = Cx(&0)}`,
  ("@binding:Complex/cpoly.ml:879:4:POLY_ROOTS_FINITE_SET:0", {miz|!(p:(complex)list). (~(poly p = poly []) ==> FINITE {x | poly p x = Cx (&0)})
proof
  let p be (complex)list;
  ((((==>) :bool->bool->bool)
    (((?) :(num->bool)->bool)
     (\(N :num).
      (((?) :((num->complex)->bool)->bool)
       (\(i :num->complex).
        (((!) :(complex->bool)->bool)
         (\(x :complex).
          ((((==>) :bool->bool->bool)
            ((((=) :complex->complex->bool)
              (((poly :(complex)list->complex->complex)
                (p :(complex)list)) (x :complex)))
             ((Cx :real->complex)
              ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((/\) :bool->bool->bool)
               ((((<) :num->num->bool) (n :num)) (N :num)))
              ((((=) :complex->complex->bool) (x :complex))
               ((i :num->complex) (n :num))))))))))))))
   ((FINITE :(complex->bool)->bool)
    ((GSPEC :(complex->bool)->complex->bool)
     (\(v :complex).
      (((?) :(complex->bool)->bool)
       (\(x :complex).
        ((((SETSPEC :complex->bool->complex->bool) (v :complex))
          ((((=) :complex->complex->bool)
            (((poly :(complex)list->complex->complex) (p :(complex)list))
             (x :complex)))
           ((Cx :real->complex)
            ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))
         (x :complex)))))))) [sufficient]
  proof
    now [sufficient2]
      let N be num;
      thus (exists i.
           forall x. poly p x = Cx (&0) ==> (exists n. n < N /\ x = i n))
      ==> FINITE {x | poly p x = Cx (&0)}
      proof
        assume exists i. forall x. poly p x = Cx (&0) ==> (exists n. n < N /\ x = i n) [given];
        consider i such that forall x. poly p x = Cx (&0) ==> (exists n. n < N /\ x = i n) [given_fact] by MESON_TAC, given;
        exists t. FINITE t /\ {x | poly p x = Cx (&0)} SUBSET t [sufficient3]
        proof
          take {x | exists n. n < N /\ x = i n};
          thus FINITE {x | exists n. n < N /\ x = i n}
          proof
            forall N. FINITE {x | exists n. n < N /\ x = i n} [sufficient4]
            proof
              forall N. FINITE {x | exists n. n < N /\ x = i n} [sufficient5]
              proof
                FINITE {x | exists n. n < 0 /\ x = i n} [base]
                proof
                  {x | exists n. n < 0 /\ x = i n} = {} [sufficient6] by REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; LT];
                qed by SUBGOAL_THEN (parse_term "{x:complex | ?n. n < 0 /\\ (x = i n)} = {}")
                  (fun th -> REWRITE_TAC [th; FINITE_RULES]), sufficient6;
                now [step]
                  let N be num;
                  assume FINITE {x | exists n. n < N /\ x = i n} [hyp];
                  thus FINITE {x | exists n. n < SUC N /\ x = i n}
                  proof
                    {x | exists n. n < SUC N /\ x = i n} =
                    i N INSERT {x | exists n. n < N /\ x = i n} [first] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT; LT] THEN MESON_TAC []), hyp;
                    FINITE (i N INSERT {x | exists n. n < N /\ x = i n}) [second] by MATCH_MP_TAC (CONJUNCT2 FINITE_RULES), hyp;
                  qed by SUBGOAL_THEN
                    (parse_term
                       "{x:complex | ?n. n < SUC N /\\ (x = i n)} =\n                    (i N) INSERT {x:complex | ?n. n < N /\\ (x = i n)}")
                    SUBST1_TAC, hyp, first, second;
                end;
              qed by INDUCT_TAC, base, step;
            qed by POP_ASSUM_LIST (K ALL_TAC), given_fact, sufficient5;
          qed by SPEC_TAC ((parse_term "N:num"), (parse_term "N:num")), given_fact, sufficient4;
          thus {x | poly p x = Cx (&0)} SUBSET {x | exists n. n < N /\ x = i n} by ASM_REWRITE_TAC [SUBSET; IN_ELIM_THM], given_fact;
        end;
      qed by MATCH_MP_TAC FINITE_SUBSET, sufficient3;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN (parse_term "N:num") MP_TAC), sufficient2;
qed by REWRITE_TAC [POLY_ROOTS_FINITE], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Conversions to perform operations if coefficients are rational constants. *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_RAT_MUL_CONV =
  GEN_REWRITE_CONV I [GSYM CX_MUL] THENC RAND_CONV REAL_RAT_MUL_CONV;;

let COMPLEX_RAT_ADD_CONV =
  GEN_REWRITE_CONV I [GSYM CX_ADD] THENC RAND_CONV REAL_RAT_ADD_CONV;;

let COMPLEX_RAT_EQ_CONV =
  GEN_REWRITE_CONV I [CX_INJ] THENC REAL_RAT_EQ_CONV;;

let POLY_CMUL_CONV =
  let cmul_conv0 = GEN_REWRITE_CONV I [CONJUNCT1 poly_cmul]
  and cmul_conv1 = GEN_REWRITE_CONV I [CONJUNCT2 poly_cmul] in
  let rec POLY_CMUL_CONV tm =
   (cmul_conv0 ORELSEC
    (cmul_conv1 THENC
     LAND_CONV COMPLEX_RAT_MUL_CONV THENC
     RAND_CONV POLY_CMUL_CONV)) tm in
  POLY_CMUL_CONV;;

let POLY_ADD_CONV =
  let add_conv0 = GEN_REWRITE_CONV I (butlast (CONJUNCTS POLY_ADD_CLAUSES))
  and add_conv1 = GEN_REWRITE_CONV I [last (CONJUNCTS POLY_ADD_CLAUSES)] in
  let rec POLY_ADD_CONV tm =
   (add_conv0 ORELSEC
    (add_conv1 THENC
     LAND_CONV COMPLEX_RAT_ADD_CONV THENC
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
      (\n. if n = [] then if h = Cx(&0) then [] else [h] else CONS h n)
      (normalize t)`,
    ("@binding:Complex/cpoly.ml:946:12:__miz3_local_43101:0", {miz|parameter h be complex;
parameter t be (complex)list;
normalize (CONS h t) =
(\n. if n = [] then if h = Cx (&0) then [] else [h] else CONS h n)
(normalize t) by REWRITE_TAC [normalize];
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
     RATOR_CONV(RAND_CONV(RATOR_CONV(LAND_CONV COMPLEX_RAT_EQ_CONV))) THENC
     norm_conv2)) tm in
  POLY_NORMALIZE_CONV;;

(* ------------------------------------------------------------------------- *)
(* Now we're finished with polynomials...                                    *)
(* ------------------------------------------------------------------------- *)

(************** keep this for now

do_list reduce_interface
 ["divides",`poly_divides:complex list->complex list->bool`;
  "exp",`poly_exp:complex list -> num -> complex list`;
  "diff",`poly_diff:complex list->complex list`];;

unparse_as_infix "exp";;

 ****************)

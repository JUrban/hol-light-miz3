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
  ("@binding:Library/poly.ml:33:4:POLY_CONST:0", {miz|forall c x. poly [c] x = c by (REWRITE_TAC [poly] THEN REAL_ARITH_TAC);
|miz}));;

let POLY_X = Miz3_inline.prove
 (`!c x. poly [&0; &1] x = x`,
  ("@binding:Library/poly.ml:37:4:POLY_X:0", {miz|forall (c:?169531) x. poly [&0; &1] x = x by (REWRITE_TAC [poly] THEN REAL_ARITH_TAC);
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
  ("@binding:Library/poly.ml:83:4:LENGTH_POLY_DIFF_AUX:0", {miz|forall l n. LENGTH (poly_diff_aux n l) = LENGTH l
proof
  set P = (\l:(real)list. forall n. LENGTH (poly_diff_aux n l) = LENGTH l);
  (P []) [empty] by SIMP_TAC, poly_diff_aux;
  now [step]
    let h be real;
    let t be (real)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, LENGTH, poly_diff_aux, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let LENGTH_POLY_DIFF = Miz3_inline.prove
 (`!l. LENGTH(poly_diff l) = PRE(LENGTH l)`,
  ("@binding:Library/poly.ml:87:4:LENGTH_POLY_DIFF:0", {miz|forall l. LENGTH (poly_diff l) = PRE (LENGTH l)
proof
  set P = (\l:(real)list. LENGTH (poly_diff l) = PRE (LENGTH l));
  (P []) [empty] by SIMP_TAC, LENGTH, PRE, poly_diff;
  now [step]
    let h be real;
    let t be (real)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, LENGTH, LENGTH_POLY_DIFF_AUX, NOT_CONS_NIL, PRE, TL, poly_diff, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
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
[] ++ p2 = p2 /\
p1 ++ [] = p1 /\
CONS h1 t1 ++ CONS h2 t2 = CONS (h1 + h2) (t1 ++ t2)
proof
  p1 ++ [] = p1 [sufficient]
  proof
    forall p1. p1 ++ [] = p1 [sufficient2]
    proof
      ([] ++ [] = []) [base] by ASM_REWRITE_TAC [poly_add];
      now [step]
        let h be real;
        let t be (real)list;
        thus CONS h t ++ [] = CONS h t by ASM_REWRITE_TAC [poly_add];
      end;
    qed by LIST_INDUCT_TAC, base, step;
  qed by SPEC_TAC ((parse_term "p1:real list"), (parse_term "p1:real list")), sufficient2;
qed by REWRITE_TAC [poly_add; NOT_CONS_NIL; HD; TL], sufficient;
|miz}));;

let POLY_CMUL_CLAUSES = Miz3_inline.prove
 (`(c ## [] = []) /\
   (c ## (CONS h t) = CONS (c * h) (c ## t))`,
  ("@binding:Library/poly.ml:104:4:POLY_CMUL_CLAUSES:0", {miz|parameter h c be real;
parameter t be (real)list;
c ## [] = [] /\ c ## CONS h t = CONS (c * h) (c ## t) by REWRITE_TAC [poly_cmul];
|miz}));;

let POLY_NEG_CLAUSES = Miz3_inline.prove
 (`(neg [] = []) /\
   (neg (CONS h t) = CONS (--h) (neg t))`,
  ("@binding:Library/poly.ml:109:4:POLY_NEG_CLAUSES:0", {miz|parameter h be real;
parameter t be (real)list;
neg [] = [] /\ neg (CONS h t) = CONS (--h) (neg t) by REWRITE_TAC [poly_neg; POLY_CMUL_CLAUSES; REAL_MUL_LNEG; REAL_MUL_LID];
|miz}));;

let POLY_MUL_CLAUSES = Miz3_inline.prove
 (`([] ** p2 = []) /\
   ([h1] ** p2 = h1 ## p2) /\
   ((CONS h1 (CONS k1 t1)) ** p2 = h1 ## p2 ++ CONS (&0) (CONS k1 t1 ** p2))`,
  ("@binding:Library/poly.ml:114:4:POLY_MUL_CLAUSES:0", {miz|parameter h1 k1 be real;
parameter t1 p2 be (real)list;
[] ** p2 = [] /\
[h1] ** p2 = h1 ## p2 /\
CONS h1 (CONS k1 t1) ** p2 = h1 ## p2 ++ CONS (&0) (CONS k1 t1 ** p2) by REWRITE_TAC [poly_mul; NOT_CONS_NIL];
|miz}));;

let POLY_DIFF_CLAUSES = Miz3_inline.prove
 (`(diff [] = []) /\
   (diff [c] = []) /\
   (diff (CONS h t) = poly_diff_aux 1 t)`,
  ("@binding:Library/poly.ml:120:4:POLY_DIFF_CLAUSES:0", {miz|parameter c h be real;
parameter t be (real)list;
poly_diff [] = [] /\
poly_diff [c] = [] /\
poly_diff (CONS h t) = poly_diff_aux 1 t by REWRITE_TAC [poly_diff; NOT_CONS_NIL; HD; TL; poly_diff_aux];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Various natural consequences of syntactic definitions.                    *)
(* ------------------------------------------------------------------------- *)

let POLY_ADD = Miz3_inline.prove
 (`!p1 p2 x. poly (p1 ++ p2) x = poly p1 x + poly p2 x`,
  ("@binding:Library/poly.ml:130:4:POLY_ADD:0", {miz|forall p1 p2 x. poly (p1 ++ p2) x = poly p1 x + poly p2 x
proof
  forall p2 x. poly ([] ++ p2) x = poly [] x + poly p2 x [base] by REWRITE_TAC [poly_add; poly; REAL_ADD_LID];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall p2 x. poly (t ++ p2) x = poly t x + poly p2 x [hyp];
    thus forall p2 x. poly (CONS h t ++ p2) x = poly (CONS h t) x + poly p2 x
    proof
      forall p2 x.
          poly (if p2 = [] then CONS h t else CONS (h + HD p2) (t ++ TL p2))
          x =
          (h + x * poly t x) + poly p2 x [sufficient]
      proof
        forall x.
            poly
            (if ([] :(real)list) = ([] :(real)list)
             then CONS h t
             else CONS (h + HD ([] :(real)list)) (t ++ TL ([] :(real)list)))
            x =
            (h + x * poly t x) + poly ([] :(real)list) x [base2] by ASM_REWRITE_TAC [NOT_CONS_NIL; HD; TL; poly; REAL_ADD_RID];
        now [step2]
          let h' be real;
          let t' be (real)list;
          assume forall x.
              poly (if t' = [] then CONS h t else CONS (h + HD t') (t ++ TL t'))
              x =
              (h + x * poly t x) + poly t' x [hyp2];
          thus forall x.
              poly
              (if CONS h' t' = []
               then CONS h t
               else CONS (h + HD (CONS h' t')) (t ++ TL (CONS h' t')))
              x =
              (h + x * poly t x) + poly (CONS h' t') x by (ASM_REWRITE_TAC [NOT_CONS_NIL; HD; TL; poly; REAL_ADD_RID] THEN REAL_ARITH_TAC), hyp, hyp2;
        end;
      qed by LIST_INDUCT_TAC, base2, step2;
    qed by REWRITE_TAC [poly_add; poly; REAL_ADD_LID], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let POLY_CMUL = Miz3_inline.prove
 (`!p c x. poly (c ## p) x = c * poly p x`,
  ("@binding:Library/poly.ml:137:4:POLY_CMUL:0", {miz|forall p c x. poly (c ## p) x = c * poly p x
proof
  forall c x. poly (c ## []) x = c * poly [] x [base] by (ASM_REWRITE_TAC [poly; poly_cmul] THEN REAL_ARITH_TAC);
  now [step]
    let h be real;
    let t be (real)list;
    assume forall c x. poly (c ## t) x = c * poly t x [hyp];
    thus forall c x. poly (c ## CONS h t) x = c * poly (CONS h t) x by (ASM_REWRITE_TAC [poly; poly_cmul] THEN REAL_ARITH_TAC), hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let POLY_NEG = Miz3_inline.prove
 (`!p x. poly (neg p) x = --(poly p x)`,
  ("@binding:Library/poly.ml:142:4:POLY_NEG:0", {miz|forall p x. poly (neg p) x = --poly p x by (REWRITE_TAC [poly_neg; POLY_CMUL] THEN REAL_ARITH_TAC);
|miz}));;

let POLY_MUL = Miz3_inline.prove
 (`!x p1 p2. poly (p1 ** p2) x = poly p1 x * poly p2 x`,
  ("@binding:Library/poly.ml:147:4:POLY_MUL:0", {miz|forall x p1 p2. poly (p1 ** p2) x = poly p1 x * poly p2 x
proof
  let x be real;
  forall p2. poly ([] ** p2) x = poly [] x * poly p2 x [base] by REWRITE_TAC [poly_mul; poly; REAL_MUL_LZERO; POLY_CMUL; POLY_ADD];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall p2. poly (t ** p2) x = poly t x * poly p2 x [hyp];
    thus forall p2. poly (CONS h t ** p2) x = poly (CONS h t) x * poly p2 x
    proof
      forall p2.
          poly (if t = [] then h ## p2 else h ## p2 ++ CONS (&0) (t ** p2)) x =
          (h + x * poly t x) * poly p2 x [sufficient]
      proof
        forall h p2.
            poly (if t = [] then h ## p2 else h ## p2 ++ CONS (&0) (t ** p2)) x =
            (h + x * poly t x) * poly p2 x [sufficient2]
        proof
          forall t h p2.
              poly (if t = [] then h ## p2 else h ## p2 ++ CONS (&0) (t ** p2)) x =
              (h + x * poly t x) * poly p2 x [sufficient3]
          proof
            forall h p2.
                poly
                (if ([] :(real)list) = ([] :(real)list)
                 then h ## p2
                 else h ## p2 ++ CONS (&0) (([] :(real)list) ** p2))
                x =
                (h + x * poly ([] :(real)list) x) * poly p2 x [base2] by REWRITE_TAC
              [poly_mul;
              POLY_CMUL;
              POLY_ADD;
              poly;
              POLY_CMUL;
              REAL_MUL_RZERO;
              REAL_ADD_RID;
              NOT_CONS_NIL], hyp;
            now [step2]
              let h be real;
              let t' be (real)list;
              assume forall h p2.
                  poly (if t' = [] then h ## p2 else h ## p2 ++ CONS (&0) (t' ** p2))
                  x =
                  (h + x * poly t' x) * poly p2 x [hyp2];
              thus forall h' p2.
                  poly
                  (if CONS h t' = []
                   then h' ## p2
                   else h' ## p2 ++ CONS (&0) (CONS h t' ** p2))
                  x =
                  (h' + x * poly (CONS h t') x) * poly p2 x
              proof
                forall h' p2.
                    h' * poly p2 x +
                    &0 +
                    x *
                    poly (if t' = [] then h ## p2 else h ## p2 ++ CONS (&0) (t' ** p2))
                    x =
                    (h' + x * (h + x * poly t' x)) * poly p2 x [sufficient4] by (ASM_REWRITE_TAC [POLY_ADD; POLY_CMUL; poly] THEN REAL_ARITH_TAC), hyp, hyp2;
              qed by REWRITE_TAC
                [poly_mul;
                POLY_CMUL;
                POLY_ADD;
                poly;
                POLY_CMUL;
                REAL_MUL_RZERO;
                REAL_ADD_RID;
                NOT_CONS_NIL], hyp, hyp2, sufficient4;
            end;
          qed by LIST_INDUCT_TAC, base2, step2;
        qed by SPEC_TAC ((parse_term "t:real list"), (parse_term "t:real list")), hyp, sufficient3;
      qed by SPEC_TAC ((parse_term "h:real"), (parse_term "h:real")), hyp, sufficient2;
    qed by REWRITE_TAC [poly_mul; poly; REAL_MUL_LZERO; POLY_CMUL; POLY_ADD], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let POLY_EXP = Miz3_inline.prove
 (`!p n x. poly (p exp n) x = (poly p x) pow n`,
  ("@binding:Library/poly.ml:159:4:POLY_EXP:0", {miz|forall p n x. poly (poly_exp p n) x = poly p x pow n
proof
  let p be (real)list;
  forall x. poly (poly_exp p 0) x = poly p x pow 0 [base]
  proof
    forall x. poly [&1] x = &1 [sufficient] by (REWRITE_TAC [poly] THEN REAL_ARITH_TAC);
  qed by ASM_REWRITE_TAC [poly_exp; real_pow; POLY_MUL], sufficient;
  now [step]
    let n be num;
    assume forall x. poly (poly_exp p n) x = poly p x pow n [hyp];
    thus forall x. poly (poly_exp p (SUC n)) x = poly p x pow SUC n by ASM_REWRITE_TAC [poly_exp; real_pow; POLY_MUL], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The derivative is a bit more complicated.                                 *)
(* ------------------------------------------------------------------------- *)

let POLY_DIFF_LEMMA = Miz3_inline.prove
 (`!l n x. ((\x. (x pow (SUC n)) * poly l x) diffl
                   ((x pow n) * poly (poly_diff_aux (SUC n) l) x))(x)`,
  ("@binding:Library/poly.ml:169:4:POLY_DIFF_LEMMA:0", {miz|forall l n x.
    ((\x. x pow SUC n * poly l x) diffl
     x pow n * poly (poly_diff_aux (SUC n) l) x)
    x
proof
  forall n x.
      ((\x. x pow SUC n * poly [] x) diffl
       x pow n * poly (poly_diff_aux (SUC n) []) x)
      x [base] by REWRITE_TAC [poly; poly_diff_aux; REAL_MUL_RZERO; DIFF_CONST];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall n x.
        ((\x. x pow SUC n * poly t x) diffl
         x pow n * poly (poly_diff_aux (SUC n) t) x)
        x [hyp];
    thus forall n x.
        ((\x. x pow SUC n * poly (CONS h t) x) diffl
         x pow n * poly (poly_diff_aux (SUC n) (CONS h t)) x)
        x
    proof
      forall n x.
          ((\x. x pow SUC n * (h + x * poly t x)) diffl
           x pow n *
           (&(SUC n) * h + x * poly (poly_diff_aux (SUC (SUC n)) t) x))
          x [sufficient]
      proof
        let n be num;
        let x be real;
        ((\x. x pow SUC (SUC n) * poly t x) diffl
         x pow SUC n * poly (poly_diff_aux (SUC (SUC n)) t) x)
        x [fact] by SPECL [`SUC n`; `x:real`], hyp;
        ((\x. x pow SUC n * h) diffl x pow n * &(SUC n) * h) x [first]
        proof
          (forall x. ((\x. x pow SUC n) diffl &(SUC n) * x pow (SUC n - 1)) x)
          ==> ((\x. x pow SUC n) diffl x pow n * &(SUC n)) x [sufficient10] by (REWRITE_TAC [SUC_SUB1] THEN DISCH_THEN ((o) MATCH_ACCEPT_TAC (ONCE_REWRITE_RULE [REAL_MUL_SYM])));
          ((\x. x pow SUC n) diffl x pow n * &(SUC n)) x [sufficient9] by MP_TAC (SPEC `SUC n` DIFF_POW), sufficient10;
          (forall c l x.
               ((\x. x pow SUC n) diffl l) x
               ==> ((\x. c * x pow SUC n) diffl c * l) x)
          ==> ((\x. h * x pow SUC n) diffl h * x pow n * &(SUC n)) x [sufficient8] by DISCH_THEN MATCH_MP_TAC, sufficient9;
          (forall c l x.
               ((\x. x pow SUC n) diffl l) x
               ==> ((\x. c * (\x. x pow SUC n) x) diffl c * l) x)
          ==> ((\x. h * x pow SUC n) diffl h * x pow n * &(SUC n)) x [sufficient7] by BETA_TAC, sufficient8;
          ((\x. h * x pow SUC n) diffl h * x pow n * &(SUC n)) x [sufficient6] by MP_TAC (SPEC `\x. x pow (SUC n)` DIFF_CMUL), sufficient7;
          ((\x. x pow SUC n * h) diffl (x pow n * &(SUC n)) * h) x [sufficient5] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient6;
        qed by REWRITE_TAC [REAL_MUL_ASSOC], sufficient5;
        ((\x. x pow SUC n * h) diffl x pow n * &(SUC n) * h) x /\
        ((\x. x pow SUC (SUC n) * poly t x) diffl
         x pow SUC n * poly (poly_diff_aux (SUC (SUC n)) t) x)
        x
        ==> ((\x. x pow SUC n * h + x pow SUC (SUC n) * poly t x) diffl
             (x pow n * &(SUC n)) * h +
             x pow SUC n * poly (poly_diff_aux (SUC (SUC n)) t) x)
            x [second]
        proof
          ((\x. (\x. x pow SUC n * h) x + (\x. x pow SUC (SUC n) * poly t x) x) diffl
           x pow n * &(SUC n) * h +
           x pow SUC n * poly (poly_diff_aux (SUC (SUC n)) t) x)
          x
          ==> ((\x. x pow SUC n * h + x pow SUC (SUC n) * poly t x) diffl
               (x pow n * &(SUC n)) * h +
               x pow SUC n * poly (poly_diff_aux (SUC (SUC n)) t) x)
              x [sufficient11] by (BETA_TAC THEN REWRITE_TAC [REAL_MUL_ASSOC]);
        qed by DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_ADD)), sufficient11;
        ((\x. x pow SUC (SUC n) * poly t x) diffl
         x pow SUC n * poly (poly_diff_aux (SUC (SUC n)) t) x)
        x
        ==> ((\x. x pow SUC n * h + x pow SUC (SUC n) * poly t x) diffl
             (x pow n * &(SUC n)) * h +
             x pow SUC n * poly (poly_diff_aux (SUC (SUC n)) t) x)
            x [sufficient4] by SUBGOAL_THEN
          `(((\x. (x pow (SUC n)) * h)) diffl
                                ((x pow n) * &(SUC n) * h))(x)`
          (fun th -> DISCH_THEN ((o) MP_TAC (CONJ th))), first, second;
        ((\x. x pow SUC n * h + x pow SUC (SUC n) * poly t x) diffl
         (x pow n * &(SUC n)) * h +
         x pow SUC n * poly (poly_diff_aux (SUC (SUC n)) t) x)
        x [sufficient3] by MATCH_MP_TAC, sufficient4, fact;
        ((\x. x pow SUC n * h + (x pow SUC n * x) * poly t x) diffl
         (x pow n * &(SUC n)) * h +
         (x pow n * x) * poly (poly_diff_aux (SUC (SUC n)) t) x)
        x [sufficient2] by ONCE_REWRITE_TAC [GSYM (ONCE_REWRITE_RULE [REAL_MUL_SYM] (CONJUNCT2 pow))], sufficient3;
      qed by REWRITE_TAC [REAL_LDISTRIB; REAL_MUL_ASSOC], sufficient2;
    qed by REWRITE_TAC [poly; poly_diff_aux; REAL_MUL_RZERO; DIFF_CONST], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let POLY_DIFF = Miz3_inline.prove
 (`!l x. ((\x. poly l x) diffl (poly (diff l) x))(x)`,
  ("@binding:Library/poly.ml:189:4:POLY_DIFF:0", {miz|forall l x. ((\x. poly l x) diffl poly (poly_diff l) x) x
proof
  forall x. ((\x. poly [] x) diffl poly (poly_diff []) x) x [base]
  proof
    forall x. ((\x. poly [] x) diffl poly [] x) x [sufficient] by (ONCE_REWRITE_TAC [SYM (ETA_CONV `\x. poly l x`)] THEN REWRITE_TAC [poly; DIFF_CONST]);
  qed by REWRITE_TAC [POLY_DIFF_CLAUSES], sufficient;
  now [step]
    let h be real;
    let t be (real)list;
    assume forall x. ((\x. poly t x) diffl poly (poly_diff t) x) x [hyp];
    thus forall x.
        ((\x. poly (CONS h t) x) diffl poly (poly_diff (CONS h t)) x) x
    proof
      forall x. ((\x. h + x * poly t x) diffl poly (poly_diff_aux 1 t) x) x [sufficient4]
      proof
        let x be real;
        ((\x. (\x. h) x + (\x. x * poly t x) x) diffl
         &0 + poly (poly_diff_aux 1 t) x)
        x
        ==> ((\x. h + x * poly t x) diffl poly (poly_diff_aux 1 t) x) x [sufficient10] by (BETA_TAC THEN REWRITE_TAC [REAL_ADD_LID]), hyp;
        ((\x. h) diffl &0) x /\
        ((\x. x * poly t x) diffl poly (poly_diff_aux 1 t) x) x
        ==> ((\x. h + x * poly t x) diffl poly (poly_diff_aux 1 t) x) x [sufficient9] by DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_ADD)), hyp, sufficient10;
        ((\x. x * poly t x) diffl poly (poly_diff_aux 1 t) x) x
        ==> ((\x. h + x * poly t x) diffl poly (poly_diff_aux 1 t) x) x [sufficient8] by DISCH_THEN
          ((o) MP_TAC
             (CONJ (SPECL [`h:real`; `x:real`] DIFF_CONST))), hyp, sufficient9;
        ((\x. x pow 1 * poly t x) diffl poly (poly_diff_aux 1 t) x) x
        ==> ((\x. h + x * poly t x) diffl poly (poly_diff_aux 1 t) x) x [sufficient7] by REWRITE_TAC [POW_1], sufficient8;
        ((\x. x pow 1 * poly t x) diffl x pow 0 * poly (poly_diff_aux 1 t) x) x
        ==> ((\x. h + x * poly t x) diffl poly (poly_diff_aux 1 t) x) x [sufficient6] by REWRITE_TAC [pow; REAL_MUL_LID], sufficient7;
        ((\x. x pow SUC 0 * poly t x) diffl
         x pow 0 * poly (poly_diff_aux (SUC 0) t) x)
        x
        ==> ((\x. h + x * poly t x) diffl poly (poly_diff_aux 1 t) x) x [sufficient5] by REWRITE_TAC [SYM (num_CONV `1`)], sufficient6;
      qed by MP_TAC
        (SPECL [`t:(real)list`; `0`; `x:real`]
           POLY_DIFF_LEMMA), hyp, sufficient5;
      forall x.
          ((\x. (\x. poly (CONS h t) x) x) diffl
           (\x. poly (poly_diff_aux 1 t) x) x)
          x [sufficient3] by REWRITE_TAC [poly; DIFF_CONST], sufficient4;
      forall x. ((\x. poly (CONS h t) x) diffl poly (poly_diff_aux 1 t) x) x [sufficient2] by ONCE_REWRITE_TAC [SYM (ETA_CONV `\x. poly l x`)], sufficient3;
    qed by REWRITE_TAC [POLY_DIFF_CLAUSES], sufficient2;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Trivial consequences.                                                     *)
(* ------------------------------------------------------------------------- *)

let POLY_DIFFERENTIABLE = Miz3_inline.prove
 (`!l x. (\x. poly l x) differentiable x`,
  ("@binding:Library/poly.ml:206:4:POLY_DIFFERENTIABLE:0", {miz|forall l x. (\x. poly l x) differentiable x
proof
  let l be (real)list;
  let x be real;
  exists l'. ((\x. poly l x) diffl l') x [sufficient]
  proof
    take poly (poly_diff l) x;
  qed by REWRITE_TAC [POLY_DIFF];
qed by REWRITE_TAC [differentiable], sufficient;
|miz}));;

let POLY_CONT = Miz3_inline.prove
 (`!l x. (\x. poly l x) contl x`,
  ("@binding:Library/poly.ml:212:4:POLY_CONT:0", {miz|forall l x. (\x. poly l x) contl x
proof
  let l be (real)list;
  let x be real;
  exists l'. ((\x. poly l x) diffl l') x [sufficient]
  proof
    take poly (poly_diff l) x;
  qed by MATCH_ACCEPT_TAC POLY_DIFF;
qed by MATCH_MP_TAC DIFF_CONT, sufficient;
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
  ("@binding:Library/poly.ml:232:4:POLY_IVT_NEG:0", {miz|forall p a b.
    a < b /\ poly p a > &0 /\ poly p b < &0
    ==> (exists x. a < x /\ x < b /\ poly p x = &0)
proof
  let p be (real)list;
  let a b be real;
  assume a < b /\ poly p a > &0 /\ poly p b < &0 [hyp];
  a < b [part] by MESON_TAC, hyp;
  poly p a > &0 [part2] by MESON_TAC, hyp;
  poly p b < &0 [part3] by MESON_TAC, hyp;
  (forall a b.
       a < b /\ poly (neg p) a < &0 /\ poly (neg p) b > &0
       ==> (exists x. a < x /\ x < b /\ poly (neg p) x = &0))
  ==> (exists x. a < x /\ x < b /\ poly p x = &0) [sufficient]
  proof
    (forall a b.
         a < b /\ poly p a > &0 /\ poly p b < &0
         ==> (exists x. a < x /\ x < b /\ --poly p x = &0))
    ==> (exists x. a < x /\ x < b /\ poly p x = &0) [sufficient2]
    proof
      (a < b /\ poly p a > &0 /\ poly p b < &0
       ==> (exists x. a < x /\ x < b /\ --poly p x = &0))
      ==> (exists x. a < x /\ x < b /\ poly p x = &0) [sufficient3] by ASM_REWRITE_TAC [REAL_ARITH (parse_term "(--x = &0) <=> (x = &0)")], part, part2, part3;
    qed by DISCH_THEN ((o) MP_TAC (SPECL [parse_term "a:real"; parse_term "b:real"])), part, part2, part3, sufficient3;
  qed by REWRITE_TAC
    [POLY_NEG;
    REAL_ARITH (parse_term "(--x < &0 <=> x > &0) /\\ (--x > &0 <=> x < &0)")], part, part2, part3, sufficient2;
qed by MP_TAC (SPEC (parse_term "poly_neg p") POLY_IVT_POS), part, part2, part3, sufficient;
|miz}));;

let POLY_MVT = Miz3_inline.prove
 (`!p a b. a < b ==>
           ?x. a < x /\ x < b /\
              (poly p b - poly p a = (b - a) * poly (diff p) x)`,
  ("@binding:Library/poly.ml:241:4:POLY_MVT:0", {miz|forall p a b.
    a < b
    ==> (exists x.
             a < x /\
             x < b /\
             poly p b - poly p a = (b - a) * poly (poly_diff p) x)
proof
  let p be (real)list;
  let a b be real;
  assume a < b [hyp];
  now [sufficient3]
    let l be real;
    thus (exists z.
         a < z /\
         z < b /\
         (poly p diffl l) z /\
         poly p b - poly p a = (b - a) * l)
    ==> (exists x.
             a < x /\
             x < b /\
             poly p b - poly p a = (b - a) * poly (poly_diff p) x)
    proof
      now [sufficient4]
        let x be real;
        assume a < x [hyp2];
        assume x < b [hyp3];
        assume (poly p diffl l) x [hyp4];
        assume poly p b - poly p a = (b - a) * l [hyp5];
        thus exists x.
            a < x /\
            x < b /\
            poly p b - poly p a = (b - a) * poly (poly_diff p) x
        proof
          exists f x'. (f diffl l) x' /\ (f diffl poly (poly_diff p) x) x' [sufficient8]
          proof
            take poly p;
            take x;
          qed by ASM_REWRITE_TAC [CONV_RULE (DEPTH_CONV ETA_CONV) (SPEC_ALL POLY_DIFF)], hyp4;
          l = poly (poly_diff p) x [sufficient7] by MATCH_MP_TAC DIFF_UNIQ, sufficient8;
          (b - a) * l = (b - a) * poly (poly_diff p) x [sufficient6] by AP_TERM_TAC, sufficient7;
          a < x /\ x < b /\ poly p b - poly p a = (b - a) * poly (poly_diff p) x [sufficient5] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, sufficient6;
        qed by EXISTS_TAC `x:real`, hyp, hyp2, hyp3, hyp4, hyp5, sufficient5;
      end;
    qed by DISCH_THEN (X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC), hyp, sufficient4;
  end;
  (exists l z.
       a < z /\
       z < b /\
       (poly p diffl l) z /\
       poly p b - poly p a = (b - a) * l)
  ==> (exists x.
           a < x /\
           x < b /\
           poly p b - poly p a = (b - a) * poly (poly_diff p) x) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `l:real` MP_TAC), hyp, sufficient3;
  (a < b /\
   (forall x. a <= x /\ x <= b ==> poly p contl x) /\
   (forall x. a < x /\ x < b ==> poly p differentiable x)
   ==> (exists l z.
            a < z /\
            z < b /\
            (poly p diffl l) z /\
            poly p b - poly p a = (b - a) * l))
  ==> (exists x.
           a < x /\
           x < b /\
           poly p b - poly p a = (b - a) * poly (poly_diff p) x) [sufficient] by ASM_REWRITE_TAC
    [CONV_RULE (DEPTH_CONV ETA_CONV) (SPEC_ALL POLY_CONT);
    CONV_RULE (DEPTH_CONV ETA_CONV) (SPEC_ALL POLY_DIFFERENTIABLE)], hyp, sufficient2;
qed by MP_TAC
  (SPECL [`poly p`; `a:real`; `b:real`] MVT), hyp, sufficient;
|miz}));;

let POLY_MVT_ADD = Miz3_inline.prove
 (`!p a x. ?y. abs(y) <= abs(x) /\
               (poly p (a + x) = poly p a + x * poly (diff p) (a + y))`,
  ("@binding:Library/poly.ml:256:4:POLY_MVT_ADD:0", {miz|forall p a x.
    exists y.
        abs y <= abs x /\
        poly p (a + x) = poly p a + x * poly (poly_diff p) (a + y)
proof
  let p be (real)list;
  let a x be real;
  now [branch]
    assume x = &0 [hyp];
    thus exists y.
        abs y <= abs x /\
        poly p (a + x) = poly p a + x * poly (poly_diff p) (a + y)
    proof
      take &0;
    qed by ASM_REWRITE_TAC [REAL_LE_REFL; REAL_ADD_RID; REAL_MUL_LZERO], hyp;
  end;
  now [branch2]
    assume &0 < x [hyp2];
    thus exists y.
        abs y <= abs x /\
        poly p (a + x) = poly p a + x * poly (poly_diff p) (a + y)
    proof
      now [sufficient3]
        let z be real;
        thus a < z /\
        z < a + x /\
        poly p (a + x) - poly p a = ((a + x) - a) * poly (poly_diff p) z
        ==> (exists y.
                 abs y <= abs x /\
                 poly p (a + x) = poly p a + x * poly (poly_diff p) (a + y))
        proof
          a < z /\
          z < a + x /\
          poly p (a + x) = poly p a + x * poly (poly_diff p) z
          ==> (exists y.
                   abs y <= abs x /\
                   poly p (a + x) = poly p a + x * poly (poly_diff p) (a + y)) [sufficient4]
          proof
            assume a < z /\
            z < a + x /\
            poly p (a + x) = poly p a + x * poly (poly_diff p) z [hyp3];
            a < z [part] by MESON_TAC, hyp3;
            z < a + x [part2] by MESON_TAC, hyp3;
            poly p (a + x) = poly p a + x * poly (poly_diff p) z [part3] by MESON_TAC, hyp3;
            exists y.
                abs y <= abs x /\
                x * poly (poly_diff p) z = x * poly (poly_diff p) (a + y) [sufficient5]
            proof
              take z - a;
              z < a + x ==> a < z ==> &0 < x ==> abs (z - a) <= abs x [sufficient7] by REAL_ARITH_TAC, part3;
              abs (z - a) <= abs x [sufficient6] by MAP_EVERY UNDISCH_TAC
                [`&0 < x`; `a < z`; `z < a + x`], hyp2, part, part2, part3, sufficient7;
            qed by REWRITE_TAC [REAL_ARITH `x + (y - x) = y`], sufficient6;
          qed by ASM_REWRITE_TAC [REAL_EQ_ADD_LCANCEL], hyp2, part, part2, part3, sufficient5;
        qed by REWRITE_TAC
          [REAL_ARITH
             `(x - y = ((a + b) - a) * z) <=>
                                    (x = y + b * z)`], sufficient4;
      end;
      (exists x'.
           a < x' /\
           x' < a + x /\
           poly p (a + x) - poly p a = ((a + x) - a) * poly (poly_diff p) x')
      ==> (exists y.
               abs y <= abs x /\
               poly p (a + x) = poly p a + x * poly (poly_diff p) (a + y)) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `z:real` MP_TAC), hyp2, sufficient3;
      (a < a + x
       ==> (exists x'.
                a < x' /\
                x' < a + x /\
                poly p (a + x) - poly p a =
                ((a + x) - a) * poly (poly_diff p) x'))
      ==> (exists y.
               abs y <= abs x /\
               poly p (a + x) = poly p a + x * poly (poly_diff p) (a + y)) [sufficient] by ASM_REWRITE_TAC [REAL_LT_ADDR], hyp2, sufficient2;
    qed by MP_TAC
      (SPECL [`p:real list`; `a:real`; `a + x`]
         POLY_MVT), hyp2, sufficient;
  end;
  now [branch3]
    assume &0 < --x [hyp4];
    thus exists y.
        abs y <= abs x /\
        poly p (a + x) = poly p a + x * poly (poly_diff p) (a + y)
    proof
      now [sufficient10]
        let z be real;
        thus a + x < z /\
        z < a /\
        poly p a - poly p (a + x) = (a - (a + x)) * poly (poly_diff p) z
        ==> (exists y.
                 abs y <= abs x /\
                 poly p (a + x) = poly p a + x * poly (poly_diff p) (a + y))
        proof
          a + x < z /\
          z < a /\
          poly p a = poly p (a + x) + x * --poly (poly_diff p) z
          ==> (exists y.
                   abs y <= abs x /\
                   poly p (a + x) = poly p a + x * poly (poly_diff p) (a + y)) [sufficient11]
          proof
            assume a + x < z /\
            z < a /\
            poly p a = poly p (a + x) + x * --poly (poly_diff p) z [hyp5];
            a + x < z [part4] by MESON_TAC, hyp5;
            z < a [part5] by MESON_TAC, hyp5;
            poly p a = poly p (a + x) + x * --poly (poly_diff p) z [part6] by MESON_TAC, hyp5;
            exists y.
                abs y <= abs x /\
                poly p (a + x) =
                (poly p (a + x) + x * --poly (poly_diff p) z) +
                x * poly (poly_diff p) (a + y) [sufficient12]
            proof
              take z - a;
              z < a
              ==> a + x < z
              ==> &0 < --x
              ==> abs (z - a) <= abs x /\
                  poly p (a + x) =
                  (poly p (a + x) + x * --poly (poly_diff p) z) +
                  x * poly (poly_diff p) z [sufficient14] by REAL_ARITH_TAC, part6;
              abs (z - a) <= abs x /\
              poly p (a + x) =
              (poly p (a + x) + x * --poly (poly_diff p) z) +
              x * poly (poly_diff p) z [sufficient13] by MAP_EVERY UNDISCH_TAC
                [`&0 < --x`; `a + x < z`; `z < a`], hyp4, part4, part5, part6, sufficient14;
            qed by REWRITE_TAC [REAL_ARITH `x + (y - x) = y`], sufficient13;
          qed by ASM_REWRITE_TAC [REAL_EQ_ADD_LCANCEL], hyp4, part4, part5, part6, sufficient12;
        qed by REWRITE_TAC
          [REAL_ARITH
             `(x - y = (a - (a + b)) * z) <=>
                                    (x = y + b * --z)`], sufficient11;
      end;
      (exists x'.
           a + x < x' /\
           x' < a /\
           poly p a - poly p (a + x) = (a - (a + x)) * poly (poly_diff p) x')
      ==> (exists y.
               abs y <= abs x /\
               poly p (a + x) = poly p a + x * poly (poly_diff p) (a + y)) [sufficient9] by DISCH_THEN (X_CHOOSE_THEN `z:real` MP_TAC), hyp4, sufficient10;
      (a + x < a
       ==> (exists x'.
                a + x < x' /\
                x' < a /\
                poly p a - poly p (a + x) =
                (a - (a + x)) * poly (poly_diff p) x'))
      ==> (exists y.
               abs y <= abs x /\
               poly p (a + x) = poly p a + x * poly (poly_diff p) (a + y)) [sufficient8] by ASM_REWRITE_TAC [REAL_ARITH `a + x < a <=> &0 < --x`], hyp4, sufficient9;
    qed by MP_TAC
      (SPECL [`p:real list`; `a + x`; `a:real`]
         POLY_MVT), hyp4, sufficient8;
  end;
qed by REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
  (SPEC `x:real` REAL_LT_NEGTOTAL), branch, branch2, branch3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

let POLY_ADD_RZERO = Miz3_inline.prove
 (`!p. poly (p ++ []) = poly p`,
  ("@binding:Library/poly.ml:286:4:POLY_ADD_RZERO:0", {miz|forall p. poly (p ++ []) = poly p by REWRITE_TAC [FUN_EQ_THM; POLY_ADD; poly; REAL_ADD_RID];
|miz}));;

let POLY_MUL_ASSOC = Miz3_inline.prove
 (`!p q r. poly (p ** (q ** r)) = poly ((p ** q) ** r)`,
  ("@binding:Library/poly.ml:290:4:POLY_MUL_ASSOC:0", {miz|forall p q r. poly (p ** q ** r) = poly ((p ** q) ** r) by REWRITE_TAC [FUN_EQ_THM; POLY_MUL; REAL_MUL_ASSOC];
|miz}));;

let POLY_EXP_ADD = Miz3_inline.prove
 (`!d n p. poly(p exp (n + d)) = poly(p exp n ** p exp d)`,
  ("@binding:Library/poly.ml:294:4:POLY_EXP_ADD:0", {miz|forall d n p.
    poly (poly_exp p (n + d)) = poly (poly_exp p n ** poly_exp p d)
proof
  forall n p x.
      poly (poly_exp p (n + 0)) x =
      poly (poly_exp p n) x * poly (poly_exp p 0) x [base] by (ASM_REWRITE_TAC [POLY_MUL; ADD_CLAUSES; poly_exp; poly] THEN REAL_ARITH_TAC);
  now [step]
    let d be num;
    assume forall n p x.
        poly (poly_exp p (n + d)) x =
        poly (poly_exp p n) x * poly (poly_exp p d) x [hyp];
    thus forall n p x.
        poly (poly_exp p (n + SUC d)) x =
        poly (poly_exp p n) x * poly (poly_exp p (SUC d)) x by (ASM_REWRITE_TAC [POLY_MUL; ADD_CLAUSES; poly_exp; poly] THEN REAL_ARITH_TAC), hyp;
  end;
  forall d n p x.
      poly (poly_exp p (n + d)) x =
      poly (poly_exp p n) x * poly (poly_exp p d) x [sufficient] by INDUCT_TAC, base, step;
qed by REWRITE_TAC [FUN_EQ_THM; POLY_MUL], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas for derivatives.                                                   *)
(* ------------------------------------------------------------------------- *)

let POLY_DIFF_AUX_ADD = Miz3_inline.prove
 (`!p1 p2 n. poly (poly_diff_aux n (p1 ++ p2)) =
             poly (poly_diff_aux n p1 ++ poly_diff_aux n p2)`,
  ("@binding:Library/poly.ml:304:4:POLY_DIFF_AUX_ADD:0", {miz|forall p1 p2 n.
    poly (poly_diff_aux n (p1 ++ p2)) =
    poly (poly_diff_aux n p1 ++ poly_diff_aux n p2)
proof
  now [sufficient]
    let h h' be real;
    let t t' be (real)list;
    assume forall p2 n.
        poly (poly_diff_aux n (t ++ p2)) =
        poly (poly_diff_aux n t ++ poly_diff_aux n p2) [hyp];
    assume forall n.
        poly
        (poly_diff_aux n
        (if t' = [] then CONS h t else CONS (h + HD t') (t ++ TL t'))) =
        poly
        (if poly_diff_aux n t' = []
         then CONS (&n * h) (poly_diff_aux (SUC n) t)
         else CONS (&n * h + HD (poly_diff_aux n t'))
              (poly_diff_aux (SUC n) t ++ TL (poly_diff_aux n t'))) [hyp2];
    thus forall n.
        poly
        (poly_diff_aux n
        (if CONS h' t' = []
         then CONS h t
         else CONS (h + HD (CONS h' t')) (t ++ TL (CONS h' t')))) =
        poly
        (if CONS (&n * h') (poly_diff_aux (SUC n) t') = []
         then CONS (&n * h) (poly_diff_aux (SUC n) t)
         else CONS
              (&n * h + HD (CONS (&n * h') (poly_diff_aux (SUC n) t')))
              (poly_diff_aux (SUC n) t ++
               TL (CONS (&n * h') (poly_diff_aux (SUC n) t')))) by (ASM_REWRITE_TAC [poly_diff_aux; FUN_EQ_THM; poly; NOT_CONS_NIL; HD; TL] THEN REAL_ARITH_TAC), hyp, hyp2;
  end;
qed by REPEAT (then_ LIST_INDUCT_TAC (REWRITE_TAC [poly_diff_aux; poly_add])), sufficient;
|miz}));;

let POLY_DIFF_AUX_CMUL = Miz3_inline.prove
 (`!p c n. poly (poly_diff_aux n (c ## p)) =
           poly (c ## poly_diff_aux n p)`,
  ("@binding:Library/poly.ml:311:4:POLY_DIFF_AUX_CMUL:0", {miz|forall p c n.
    poly (poly_diff_aux n (c ## p)) = poly (c ## poly_diff_aux n p)
proof
  set P = (\p:(real)list. forall c n.
    poly (poly_diff_aux n (c ## p)) = poly (c ## poly_diff_aux n p));
  (P []) [empty] by SIMP_TAC, poly_cmul, poly_diff_aux;
  now [step]
    let h be real;
    let t be (real)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, FUN_EQ_THM, REAL_MUL_AC, poly, poly_cmul, poly_diff_aux, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let POLY_DIFF_AUX_NEG = Miz3_inline.prove
 (`!p n.  poly (poly_diff_aux n (neg p)) =
          poly (neg (poly_diff_aux n p))`,
  ("@binding:Library/poly.ml:317:4:POLY_DIFF_AUX_NEG:0", {miz|forall p n.
    poly (poly_diff_aux n (neg p)) = poly (neg (poly_diff_aux n p)) by REWRITE_TAC [poly_neg; POLY_DIFF_AUX_CMUL];
|miz}));;

let POLY_DIFF_AUX_MUL_LEMMA = Miz3_inline.prove
 (`!p n. poly (poly_diff_aux (SUC n) p) = poly (poly_diff_aux n p ++ p)`,
  ("@binding:Library/poly.ml:322:4:POLY_DIFF_AUX_MUL_LEMMA:0", {miz|forall p n.
    poly (poly_diff_aux (SUC n) p) = poly (poly_diff_aux n p ++ p)
proof
  forall n.
      poly (poly_diff_aux (SUC n) []) = poly (poly_diff_aux n [] ++ []) [base] by REWRITE_TAC [poly_diff_aux; poly_add; NOT_CONS_NIL];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall n.
        poly (poly_diff_aux (SUC n) t) = poly (poly_diff_aux n t ++ t) [hyp];
    thus forall n.
        poly (poly_diff_aux (SUC n) (CONS h t)) =
        poly (poly_diff_aux n (CONS h t) ++ CONS h t)
    proof
      forall n.
          poly (CONS (&(SUC n) * h) (poly_diff_aux (SUC (SUC n)) t)) =
          poly
          (CONS (&n * h + HD (CONS h t))
          (poly_diff_aux (SUC n) t ++ TL (CONS h t))) [sufficient] by (ASM_REWRITE_TAC [HD; TL; poly; FUN_EQ_THM] THEN REWRITE_TAC [GSYM REAL_OF_NUM_SUC; REAL_ADD_RDISTRIB; REAL_MUL_LID]), hyp;
    qed by REWRITE_TAC [poly_diff_aux; poly_add; NOT_CONS_NIL], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Final results for derivatives.                                            *)
(* ------------------------------------------------------------------------- *)

let POLY_DIFF_ADD = Miz3_inline.prove
 (`!p1 p2. poly (diff (p1 ++ p2)) =
           poly (diff p1  ++ diff p2)`,
  ("@binding:Library/poly.ml:332:4:POLY_DIFF_ADD:0", {miz|forall p1 p2.
    poly (poly_diff (p1 ++ p2)) = poly (poly_diff p1 ++ poly_diff p2)
proof
  poly (poly_diff ([] ++ [])) = poly (poly_diff [] ++ poly_diff []) [branch] by REWRITE_TAC [poly_add; poly_diff; NOT_CONS_NIL; POLY_ADD_RZERO];
  now [branch2]
    let h be real;
    let t be (real)list;
    thus poly (poly_diff ([] ++ CONS h t)) =
    poly (poly_diff [] ++ poly_diff (CONS h t)) by REWRITE_TAC [poly_add; poly_diff; NOT_CONS_NIL; POLY_ADD_RZERO];
  end;
  now [branch3]
    let h be real;
    let t be (real)list;
    thus poly (poly_diff (CONS h t ++ [])) =
    poly (poly_diff (CONS h t) ++ poly_diff []) by REWRITE_TAC [poly_add; poly_diff; NOT_CONS_NIL; POLY_ADD_RZERO];
  end;
  now [branch4]
    let h h' be real;
    let t t' be (real)list;
    assume forall p2.
        poly (poly_diff (t ++ p2)) = poly (poly_diff t ++ poly_diff p2) [hyp3];
    assume poly (poly_diff (CONS h t ++ t')) =
    poly (poly_diff (CONS h t) ++ poly_diff t') [hyp4];
    thus poly (poly_diff (CONS h t ++ CONS h' t')) =
    poly (poly_diff (CONS h t) ++ poly_diff (CONS h' t')) by (REWRITE_TAC [poly_add; poly_diff; NOT_CONS_NIL; POLY_ADD_RZERO] THEN ASM_REWRITE_TAC [HD; TL; POLY_DIFF_AUX_ADD]), hyp3, hyp4;
  end;
qed by REPEAT LIST_INDUCT_TAC, branch, branch2, branch3, branch4;
|miz}));;

let POLY_DIFF_CMUL = Miz3_inline.prove
 (`!p c. poly (diff (c ## p)) = poly (c ## diff p)`,
  ("@binding:Library/poly.ml:339:4:POLY_DIFF_CMUL:0", {miz|forall p c. poly (poly_diff (c ## p)) = poly (c ## poly_diff p)
proof
  set P = (\p:(real)list. forall c. poly (poly_diff (c ## p)) = poly (c ## poly_diff p));
  (P []) [empty] by SIMP_TAC, poly_cmul, poly_diff;
  now [step]
    let h be real;
    let t be (real)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, NOT_CONS_NIL, POLY_DIFF_AUX_CMUL, TL, poly_cmul, poly_diff, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let POLY_DIFF_NEG = Miz3_inline.prove
 (`!p. poly (diff (neg p)) = poly (neg (diff p))`,
  ("@binding:Library/poly.ml:344:4:POLY_DIFF_NEG:0", {miz|forall p. poly (poly_diff (neg p)) = poly (neg (poly_diff p)) by REWRITE_TAC [poly_neg; POLY_DIFF_CMUL];
|miz}));;

let POLY_DIFF_MUL_LEMMA = Miz3_inline.prove
 (`!t h. poly (diff (CONS h t)) =
         poly (CONS (&0) (diff t) ++ t)`,
  ("@binding:Library/poly.ml:348:4:POLY_DIFF_MUL_LEMMA:0", {miz|forall t h.
    poly (poly_diff (CONS h t)) = poly (CONS (&0) (poly_diff t) ++ t)
proof
  forall h.
      poly (poly_diff_aux 1 (TL [h])) =
      poly
      (CONS (&0)
       (if ([] :(real)list) = ([] :(real)list)
        then ([] :(real)list)
        else poly_diff_aux 1 (TL ([] :(real)list))) ++
       ([] :(real)list)) [base] by REWRITE_TAC [poly_diff_aux; NOT_CONS_NIL; HD; TL; FUN_EQ_THM; poly; poly_add; REAL_MUL_RZERO; REAL_ADD_LID];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall h.
        poly (poly_diff_aux 1 (TL (CONS h t))) =
        poly
        (CONS (&0) (if t = [] then [] else poly_diff_aux 1 (TL t)) ++ t) [hyp];
    thus forall h'.
        poly (poly_diff_aux 1 (TL (CONS h' (CONS h t)))) =
        poly
        (CONS (&0)
         (if CONS h t = [] then [] else poly_diff_aux 1 (TL (CONS h t))) ++
         CONS h t)
    proof
      poly (CONS (&1 * h) (poly_diff_aux (SUC 1) t)) =
      poly (CONS (&0) (poly_diff_aux 1 t) ++ CONS h t) [sufficient2] by (REWRITE_TAC [FUN_EQ_THM; poly; POLY_DIFF_AUX_MUL_LEMMA; POLY_ADD] THEN REAL_ARITH_TAC), hyp;
    qed by REWRITE_TAC [poly_diff_aux; NOT_CONS_NIL; HD; TL], sufficient2;
  end;
  forall t h.
      poly (poly_diff_aux 1 (TL (CONS h t))) =
      poly
      (CONS (&0) (if t = [] then [] else poly_diff_aux 1 (TL t)) ++ t) [sufficient] by LIST_INDUCT_TAC, base, step;
qed by REWRITE_TAC [poly_diff; NOT_CONS_NIL], sufficient;
|miz}));;

let POLY_DIFF_MUL = Miz3_inline.prove
 (`!p1 p2. poly (diff (p1 ** p2)) =
           poly (p1 ** diff p2 ++ diff p1 ** p2)`,
  ("@binding:Library/poly.ml:357:4:POLY_DIFF_MUL:0", {miz|forall p1 p2.
    poly (poly_diff (p1 ** p2)) =
    poly (p1 ** poly_diff p2 ++ poly_diff p1 ** p2)
proof
  forall p2.
      poly (poly_diff ([] ** p2)) =
      poly ([] ** poly_diff p2 ++ poly_diff [] ** p2) [base] by REWRITE_TAC [poly_mul; poly_diff; poly_add];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall p2.
        poly (poly_diff (t ** p2)) =
        poly (t ** poly_diff p2 ++ poly_diff t ** p2) [hyp];
    thus forall p2.
        poly (poly_diff (CONS h t ** p2)) =
        poly (CONS h t ** poly_diff p2 ++ poly_diff (CONS h t) ** p2)
    proof
      forall p2.
          poly
          (poly_diff
          (if t = [] then h ## p2 else h ## p2 ++ CONS (&0) (t ** p2))) =
          poly
          ((if t = []
            then h ## poly_diff p2
            else h ## poly_diff p2 ++ CONS (&0) (t ** poly_diff p2)) ++
           poly_diff (CONS h t) ** p2) [sufficient]
      proof
        let p2 be (real)list;
        cases;
        suppose (t = []) [case_hyp];
          poly (poly_diff (h ## p2)) =
          poly (h ## poly_diff p2 ++ poly_diff [h] ** p2) [sufficient2] by REWRITE_TAC [POLY_DIFF_CLAUSES; poly_add; poly_mul; POLY_ADD_RZERO; POLY_DIFF_CMUL];
          poly (poly_diff (h ## p2)) =
          poly
          ((if true
            then h ## poly_diff p2
            else h ## poly_diff p2 ++ CONS (&0) (t ** poly_diff p2)) ++
           poly_diff (CONS h t) ** p2) [reduced] by ASM_REWRITE_TAC [], hyp, case_hyp, sufficient2;
        qed by REWRITE_TAC, case_hyp, reduced;
        suppose ~(t = []) [case_hyp2];
          forall x.
              poly (poly_diff (h ## p2)) x +
              (&0 + x * poly (poly_diff (t ** p2)) x) +
              poly t x * poly p2 x =
              (poly (h ## poly_diff p2) x +
               &0 +
               x * poly t x * poly (poly_diff p2) x) +
              ((&0 + x * poly (poly_diff t) x) + poly t x) * poly p2 x [sufficient5] by (ASM_REWRITE_TAC [POLY_DIFF_CMUL; POLY_ADD; POLY_MUL] THEN REAL_ARITH_TAC), hyp, case_hyp2;
          forall x.
              poly (poly_diff (h ## p2)) x +
              poly (poly_diff (CONS (&0) (t ** p2))) x =
              (poly (h ## poly_diff p2) x +
               poly (CONS (&0) (t ** poly_diff p2)) x) +
              poly (poly_diff (CONS h t) ** p2) x [sufficient4] by REWRITE_TAC [poly; POLY_ADD; POLY_DIFF_MUL_LEMMA; POLY_MUL], sufficient5;
          poly (poly_diff (h ## p2 ++ CONS (&0) (t ** p2))) =
          poly
          ((h ## poly_diff p2 ++ CONS (&0) (t ** poly_diff p2)) ++
           poly_diff (CONS h t) ** p2) [sufficient3] by REWRITE_TAC [FUN_EQ_THM; POLY_DIFF_ADD; POLY_ADD], sufficient4;
          poly (poly_diff (h ## p2 ++ CONS (&0) (t ** p2))) =
          poly
          ((if false
            then h ## poly_diff p2
            else h ## poly_diff p2 ++ CONS (&0) (t ** poly_diff p2)) ++
           poly_diff (CONS h t) ** p2) [reduced2] by ASM_REWRITE_TAC [], hyp, case_hyp2, sufficient3;
        qed by REWRITE_TAC, case_hyp2, reduced2;
      end;
    qed by REWRITE_TAC [poly_mul], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let POLY_DIFF_EXP = Miz3_inline.prove
 (`!p n. poly (diff (p exp (SUC n))) =
         poly ((&(SUC n) ## (p exp n)) ** diff p)`,
  ("@binding:Library/poly.ml:371:4:POLY_DIFF_EXP:0", {miz|forall p n.
    poly (poly_diff (poly_exp p (SUC n))) =
    poly ((&(SUC n) ## poly_exp p n) ** poly_diff p)
proof
  let p be (real)list;
  poly (poly_diff (poly_exp p (SUC 0))) =
  poly ((&(SUC 0) ## poly_exp p 0) ** poly_diff p) [base]
  proof
    forall x.
        poly p x * poly (poly_diff [&1]) x +
        poly (poly_diff p) x * poly [&1] x =
        (&(SUC 0) * poly [&1] x) * poly (poly_diff p) x [sufficient3] by (REWRITE_TAC [poly; POLY_DIFF_CLAUSES; ADD1; ADD_CLAUSES] THEN REAL_ARITH_TAC);
    poly (p ** poly_diff [&1] ++ poly_diff p ** [&1]) =
    poly ((&(SUC 0) ## [&1]) ** poly_diff p) [sufficient2] by REWRITE_TAC [FUN_EQ_THM; POLY_MUL; POLY_ADD; POLY_CMUL], sufficient3;
    poly (poly_diff (p ** poly_exp p 0)) =
    poly ((&(SUC 0) ## [&1]) ** poly_diff p) [sufficient] by REWRITE_TAC [poly_exp; POLY_DIFF_MUL], sufficient2;
  qed by ONCE_REWRITE_TAC [poly_exp], sufficient;
  now [step]
    let n be num;
    assume poly (poly_diff (poly_exp p (SUC n))) =
    poly ((&(SUC n) ## poly_exp p n) ** poly_diff p) [hyp];
    thus poly (poly_diff (poly_exp p (SUC (SUC n)))) =
    poly ((&(SUC (SUC n)) ## poly_exp p (SUC n)) ** poly_diff p)
    proof
      forall x.
          poly p x *
          (&(SUC n) * poly (poly_exp p n) x) *
          poly (poly_diff p) x +
          poly (poly_diff p) x * poly p x * poly (poly_exp p n) x =
          (&(SUC (SUC n)) * poly p x * poly (poly_exp p n) x) *
          poly (poly_diff p) x [sufficient7] by (REWRITE_TAC [ADD1; GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC), hyp;
      forall x.
          poly p x *
          (&(SUC n) * poly (poly_exp p n) x) *
          poly (poly_diff p) x +
          poly (poly_diff p) x * poly (poly_exp p (SUC n)) x =
          (&(SUC (SUC n)) * poly p x * poly (poly_exp p n) x) *
          poly (poly_diff p) x [sufficient6] by REWRITE_TAC [poly_exp; POLY_MUL], sufficient7;
      poly
      (p ** poly_diff (poly_exp p (SUC n)) ++
       poly_diff p ** poly_exp p (SUC n)) =
      poly ((&(SUC (SUC n)) ## (p ** poly_exp p n)) ** poly_diff p) [sufficient5] by ASM_REWRITE_TAC [POLY_MUL; POLY_ADD; FUN_EQ_THM; POLY_CMUL], hyp, sufficient6;
      poly (poly_diff (p ** poly_exp p (SUC n))) =
      poly ((&(SUC (SUC n)) ## (p ** poly_exp p n)) ** poly_diff p) [sufficient4] by REWRITE_TAC [POLY_DIFF_MUL], sufficient5;
    qed by ONCE_REWRITE_TAC [poly_exp], sufficient4;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let POLY_DIFF_EXP_PRIME = Miz3_inline.prove
 (`!n a. poly (diff ([--a; &1] exp (SUC n))) =
         poly (&(SUC n) ## ([--a; &1] exp n))`,
  ("@binding:Library/poly.ml:385:4:POLY_DIFF_EXP_PRIME:0", {miz|forall n a.
    poly (poly_diff (poly_exp [--a; &1] (SUC n))) =
    poly (&(SUC n) ## poly_exp [--a; &1] n)
proof
  let n be num;
  let a be real;
  forall x.
      poly (&(SUC n) ## poly_exp [--a; &1] n) x * poly [&1 * &1] x =
      poly (&(SUC n) ## poly_exp [--a; &1] n) x [sufficient3] by (REWRITE_TAC [poly] THEN REAL_ARITH_TAC);
  forall x.
      poly (&(SUC n) ## poly_exp [--a; &1] n) x *
      poly (poly_diff [--a; &1]) x =
      poly (&(SUC n) ## poly_exp [--a; &1] n) x [sufficient2] by REWRITE_TAC [poly_diff; poly_diff_aux; TL; NOT_CONS_NIL], sufficient3;
  poly ((&(SUC n) ## poly_exp [--a; &1] n) ** poly_diff [--a; &1]) =
  poly (&(SUC n) ## poly_exp [--a; &1] n) [sufficient] by REWRITE_TAC [FUN_EQ_THM; POLY_MUL], sufficient2;
qed by REWRITE_TAC [POLY_DIFF_EXP], sufficient;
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
               [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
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
  ("@binding:Library/poly.ml:453:4:POLY_ROOTS_INDEX_LEMMA:0", {miz|forall n p.
    ~(poly p = poly []) /\ LENGTH p = n
    ==> (exists i.
             forall x. poly p x = &0 ==> (exists m. m <= n /\ x = i m))
proof
  forall p.
      ~(poly p = poly []) /\ LENGTH p = 0
      ==> (exists i.
               forall x. poly p x = &0 ==> (exists m. m <= 0 /\ x = i m)) [base] by (REWRITE_TAC [LENGTH_EQ_NIL] THEN MESON_TAC []);
  now [step]
    let n be num;
    assume forall p.
        ~(poly p = poly []) /\ LENGTH p = n
        ==> (exists i.
                 forall x. poly p x = &0 ==> (exists m. m <= n /\ x = i m)) [hyp];
    thus forall p.
        ~(poly p = poly []) /\ LENGTH p = SUC n
        ==> (exists i.
                 forall x.
                     poly p x = &0 ==> (exists m. m <= SUC n /\ x = i m))
    proof
      let p be (real)list;
      assume ~(poly p = poly []) /\ LENGTH p = SUC n [hyp2];
      ~(poly p = poly []) [part] by MESON_TAC, hyp2;
      LENGTH p = SUC n [part2] by MESON_TAC, hyp2;
      cases;
      suppose exists a. poly p a = &0 [case_hyp];
        now [sufficient2]
          let a be real;
          thus poly p a = &0
          ==> (exists i.
                   forall x. poly p x = &0 ==> (exists m. m <= SUC n /\ x = i m))
          proof
            p = []
            ==> (exists i.
                     forall x. poly p x = &0 ==> (exists m. m <= SUC n /\ x = i m)) [first] by ASM_MESON_TAC [], hyp, part, part2;
            (exists q. p = [--a; &1] ** q)
            ==> (exists i.
                     forall x. poly p x = &0 ==> (exists m. m <= SUC n /\ x = i m)) [second]
            proof
              now [sufficient4]
                let q be (real)list;
                assume ~(poly ([--a; &1] ** q) = poly []) [hyp3];
                assume LENGTH ([--a; &1] ** q) = SUC n [hyp4];
                thus exists i.
                    forall x.
                        poly ([--a; &1] ** q) x = &0
                        ==> (exists m. m <= SUC n /\ x = i m)
                proof
                  LENGTH q = n
                  ==> ~(poly ([--a; &1] ** q) = poly [])
                  ==> (forall p.
                           ~(poly p = poly []) /\ LENGTH p = n
                           ==> (exists i.
                                    forall x.
                                        poly p x = &0 ==> (exists m. m <= n /\ x = i m)))
                  ==> (exists i.
                           forall x.
                               poly ([--a; &1] ** q) x = &0
                               ==> (exists m. m <= SUC n /\ x = i m)) [sufficient8]
                  proof
                    assume LENGTH q = n [hyp5];
                    cases;
                    suppose (poly q = poly []) [case_hyp2];
                    qed by ASM_REWRITE_TAC [POLY_MUL; poly; REAL_MUL_RZERO; FUN_EQ_THM], case_hyp2;
                    suppose ~(poly q = poly []) [case_hyp3];
                      (exists i. forall x. poly q x = &0 ==> (exists m. m <= n /\ x = i m))
                      ==> (exists i.
                               forall x.
                                   poly ([--a; &1] ** q) x = &0
                                   ==> (exists m. m <= SUC n /\ x = i m)) [sufficient11]
                      proof
                        assume exists i. forall x. poly q x = &0 ==> (exists m. m <= n /\ x = i m) [given2];
                        consider i such that forall x. poly q x = &0 ==> (exists m. m <= n /\ x = i m) [given_fact] by MESON_TAC, given2;
                        take \m. if m = SUC n then a else i m;
                        forall x.
                            poly [--a; &1] x = &0 \/ poly q x = &0
                            ==> (exists m.
                                     (m = SUC n \/ m <= n) /\
                                     x = (if m = SUC n then a else i m)) [sufficient12]
                        proof
                          let x be real;
                          poly [--a; &1] x = &0
                          ==> (exists m.
                                   (m = SUC n \/ m <= n) /\ x = (if m = SUC n then a else i m)) [first2]
                          proof
                            poly [--a; &1] x = &0
                            ==> (SUC n = SUC n \/ SUC n <= n) /\
                                x = (if SUC n = SUC n then a else i (SUC n)) [sufficient13] by (REWRITE_TAC [poly] THEN REAL_ARITH_TAC), hyp5, case_hyp3, given_fact;
                          qed by DISCH_THEN (fun th -> then_ (EXISTS_TAC `SUC n`) (MP_TAC th)), hyp5, case_hyp3, given_fact, sufficient13;
                          poly q x = &0
                          ==> (exists m.
                                   (m = SUC n \/ m <= n) /\ x = (if m = SUC n then a else i m)) [second2]
                          proof
                            now [sufficient15]
                              let m be num;
                              assume m <= n [hyp6];
                              assume x = i m [hyp7];
                              thus exists m. (m = SUC n \/ m <= n) /\ x = (if m = SUC n then a else i m)
                              proof
                                i m = (if m = SUC n then a else i m) [sufficient17]
                                proof
                                  cases;
                                  suppose m = SUC n [case_hyp4];
                                    m <= n ==> i (SUC n) = a [sufficient19] by (ASM_REWRITE_TAC [] THEN ARITH_TAC), hyp5, case_hyp3, given_fact, hyp7, case_hyp4;
                                    i (SUC n) = a [sufficient18] by MATCH_MP_TAC, sufficient19, hyp6;
                                    i m = a [reduced] by ASM_REWRITE_TAC [], hyp5, case_hyp3, given_fact, hyp6, hyp7, case_hyp4, sufficient18;
                                  qed by REWRITE_TAC, case_hyp4, reduced;
                                  suppose ~(m = SUC n) [case_hyp5];
                                  qed by REWRITE_TAC, case_hyp5;
                                end;
                                (m = SUC n \/ m <= n) /\ x = (if m = SUC n then a else i m) [sufficient16] by ASM_REWRITE_TAC [], hyp5, case_hyp3, given_fact, hyp6, hyp7, sufficient17;
                              qed by EXISTS_TAC `m:num`, hyp5, case_hyp3, given_fact, hyp6, hyp7, sufficient16;
                            end;
                            (exists m. m <= n /\ x = i m)
                            ==> (exists m.
                                     (m = SUC n \/ m <= n) /\ x = (if m = SUC n then a else i m)) [sufficient14] by DISCH_THEN (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC), hyp5, case_hyp3, given_fact, sufficient15;
                          qed by DISCH_THEN (ANTE_RES_THEN MP_TAC), hyp5, case_hyp3, given_fact, sufficient14;
                        qed by DISCH_THEN (DISJ_CASES_THEN MP_TAC), hyp5, case_hyp3, given_fact, first2, second2;
                      qed by REWRITE_TAC [POLY_MUL; LE; REAL_ENTIRE], sufficient12;
                      (~(poly q = poly []) /\ LENGTH q = n
                       ==> (exists i.
                                forall x. poly q x = &0 ==> (exists m. m <= n /\ x = i m)))
                      ==> (exists i.
                               forall x.
                                   poly ([--a; &1] ** q) x = &0
                                   ==> (exists m. m <= SUC n /\ x = i m)) [sufficient10] by ASM_REWRITE_TAC [], hyp5, case_hyp3, sufficient11;
                      (forall p.
                           ~(poly p = poly []) /\ LENGTH p = n
                           ==> (exists i.
                                    forall x. poly p x = &0 ==> (exists m. m <= n /\ x = i m)))
                      ==> (exists i.
                               forall x.
                                   poly ([--a; &1] ** q) x = &0
                                   ==> (exists m. m <= SUC n /\ x = i m)) [sufficient9] by DISCH_THEN ((o) MP_TAC (SPEC `q:real list`)), hyp5, case_hyp3, sufficient10;
                    qed by DISCH_THEN (K ALL_TAC), hyp5, case_hyp3, sufficient9;
                  end;
                  LENGTH ([--a; &1] ** q) = SUC n
                  ==> ~(poly ([--a; &1] ** q) = poly [])
                  ==> (forall p.
                           ~(poly p = poly []) /\ LENGTH p = n
                           ==> (exists i.
                                    forall x.
                                        poly p x = &0 ==> (exists m. m <= n /\ x = i m)))
                  ==> (exists i.
                           forall x.
                               poly ([--a; &1] ** q) x = &0
                               ==> (exists m. m <= SUC n /\ x = i m)) [sufficient7] by REWRITE_TAC [POLY_LENGTH_MUL; SUC_INJ], sufficient8;
                  ~(poly ([--a; &1] ** q) = poly [])
                  ==> (forall p.
                           ~(poly p = poly []) /\ LENGTH p = n
                           ==> (exists i.
                                    forall x.
                                        poly p x = &0 ==> (exists m. m <= n /\ x = i m)))
                  ==> (exists i.
                           forall x.
                               poly ([--a; &1] ** q) x = &0
                               ==> (exists m. m <= SUC n /\ x = i m)) [sufficient6] by MATCH_MP_TAC, sufficient7, hyp4;
                  (forall p.
                       ~(poly p = poly []) /\ LENGTH p = n
                       ==> (exists i.
                                forall x. poly p x = &0 ==> (exists m. m <= n /\ x = i m)))
                  ==> (exists i.
                           forall x.
                               poly ([--a; &1] ** q) x = &0
                               ==> (exists m. m <= SUC n /\ x = i m)) [sufficient5] by MATCH_MP_TAC, sufficient6, hyp3;
                qed by MATCH_MP_TAC, sufficient5, hyp;
              end;
            qed by DISCH_THEN (X_CHOOSE_THEN `q:real list` SUBST_ALL_TAC), hyp, part, part2, sufficient4;
            p = [] \/ (exists q. p = [--a; &1] ** q)
            ==> (exists i.
                     forall x. poly p x = &0 ==> (exists m. m <= SUC n /\ x = i m)) [sufficient3] by DISCH_THEN (DISJ_CASES_THEN MP_TAC), hyp, part, part2, first, second;
          qed by GEN_REWRITE_TAC LAND_CONV [POLY_LINEAR_DIVIDES], hyp, part, part2, sufficient3;
        end;
        (exists a. poly p a = &0)
        ==> (exists i.
                 forall x. poly p x = &0 ==> (exists m. m <= SUC n /\ x = i m)) [sufficient] by DISCH_THEN (CHOOSE_THEN MP_TAC), hyp, part, part2, sufficient2;
      qed by MATCH_MP_TAC, sufficient, case_hyp;
      suppose ~(exists a. poly p a = &0) [case_hyp6];
        (forall a. ~(poly p a = &0))
        ==> (exists i.
                 forall x. poly p x = &0 ==> (exists m. m <= SUC n /\ x = i m)) [sufficient21]
        proof
          assume forall a. ~(poly p a = &0) [hyp8];
        qed by ASM_REWRITE_TAC [], hyp8;
        ~(exists a. poly p a = &0)
        ==> (exists i.
                 forall x. poly p x = &0 ==> (exists m. m <= SUC n /\ x = i m)) [sufficient20] by REWRITE_TAC [NOT_EXISTS_THM], sufficient21;
      qed by MATCH_MP_TAC, sufficient20, case_hyp6;
    end;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let POLY_ROOTS_INDEX_LENGTH = Miz3_inline.prove
 (`!p. ~(poly p = poly [])
       ==> ?i. !x. (poly p(x) = &0) ==> ?n. n <= LENGTH p /\ (x = i n)`,
  ("@binding:Library/poly.ml:484:4:POLY_ROOTS_INDEX_LENGTH:0", {miz|!(p:(real)list). (~(poly p = poly [])
==> (exists i.
         forall x.
             poly p x = &0 ==> (exists n. n <= LENGTH p /\ x = i n))) by MESON_TAC [POLY_ROOTS_INDEX_LEMMA];
|miz}));;

let POLY_ROOTS_FINITE_LEMMA = Miz3_inline.prove
 (`!p. ~(poly p = poly [])
       ==> ?N i. !x. (poly p(x) = &0) ==> ?n:num. n < N /\ (x = i n)`,
  ("@binding:Library/poly.ml:489:4:POLY_ROOTS_FINITE_LEMMA:0", {miz|!(p:(real)list). (((((==>) :bool->bool->bool)
  (((~) :bool->bool)
   ((((=) :(real->real)->(real->real)->bool)
     ((poly :(real)list->real->real) (p :(real)list)))
    ((poly :(real)list->real->real) (NIL :(real)list)))))
 (((?) :(num->bool)->bool)
  (\(N :num).
   (((?) :((num->real)->bool)->bool)
    (\(i :num->real).
     (((!) :(real->bool)->bool)
      (\(x :real).
       ((((==>) :bool->bool->bool)
         ((((=) :real->real->bool)
           (((poly :(real)list->real->real) (p :(real)list)) (x :real)))
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
        (((?) :(num->bool)->bool)
         (\(n :num).
          ((((/\) :bool->bool->bool)
            ((((<) :num->num->bool) (n :num)) (N :num)))
           ((((=) :real->real->bool) (x :real))
            ((i :num->real) (n :num))))))))))))))) by MESON_TAC [POLY_ROOTS_INDEX_LENGTH; LT_SUC_LE];
|miz}));;

let FINITE_LEMMA = Miz3_inline.prove
 (`!i N P. (!x. P x ==> ?n:num. n < N /\ (x = i n))
           ==> ?a. !x. P x ==> x < a`,
  ("@binding:Library/poly.ml:494:4:FINITE_LEMMA:0", {miz|!(i:num->real) N P. ((forall x. P x ==> (exists n. n < N /\ x = i n))
==> (exists a. forall x. P x ==> x < a))
proof
  let i be num->real;
  forall P.
      exists a.
          (forall x. P x ==> (exists n. n < 0 /\ x = i n))
          ==> (forall x. P x ==> x < a) [base]
  proof
    forall P. exists a. (forall x. ~P x) ==> (forall x. P x ==> x < a) [sufficient2] by MESON_TAC [];
  qed by REWRITE_TAC [LT], sufficient2;
  now [step]
    let N be num;
    assume forall P.
        exists a.
            (forall x. P x ==> (exists n. n < N /\ x = i n))
            ==> (forall x. P x ==> x < a) [hyp];
    thus forall P.
        exists a.
            (forall x. P x ==> (exists n. n < SUC N /\ x = i n))
            ==> (forall x. P x ==> x < a)
    proof
      let P be real->bool;
      exists a.
          (forall x.
               (\z. P z /\ ~(z = i N)) x ==> (exists n. n < N /\ x = i n))
          ==> (forall x. (\z. P z /\ ~(z = i N)) x ==> x < a) [fact] by SPEC `\z. P z /\ ~(z = (i:num->real) N)`, hyp;
      (exists a.
           (forall x.
                (\z. P z /\ ~(z = i N)) x ==> (exists n. n < N /\ x = i n))
           ==> (forall x. (\z. P z /\ ~(z = i N)) x ==> x < a))
      ==> (exists a.
               (forall x. P x ==> (exists n. n < SUC N /\ x = i n))
               ==> (forall x. P x ==> x < a)) [sufficient3]
      proof
        assume exists a.
            (forall x.
                 (\z. P z /\ ~(z = i N)) x ==> (exists n. n < N /\ x = i n))
            ==> (forall x. (\z. P z /\ ~(z = i N)) x ==> x < a) [given];
        consider a such that (forall x. (\z. P z /\ ~(z = i N)) x ==> (exists n. n < N /\ x = i n))
        ==> (forall x. (\z. P z /\ ~(z = i N)) x ==> x < a) [given_fact] by MESON_TAC, given;
        take abs a + abs (i N) + &1;
        (forall x v. x < abs v + abs x + &1)
        ==> ((forall x. P x /\ ~(x = i N) ==> (exists n. n < N /\ x = i n))
             ==> (forall x. P x /\ ~(x = i N) ==> x < a))
        ==> (forall x. P x ==> (exists n. (n = N \/ n < N) /\ x = i n))
        ==> (forall x. P x ==> x < abs a + abs (i N) + &1) [sufficient6] by (MP_TAC (REAL_ARITH `!u v x. x < v ==> x < abs(v) + abs(u) + &1`) THEN MESON_TAC []);
        ((forall x. P x /\ ~(x = i N) ==> (exists n. n < N /\ x = i n))
         ==> (forall x. P x /\ ~(x = i N) ==> x < a))
        ==> (forall x. P x ==> (exists n. (n = N \/ n < N) /\ x = i n))
        ==> (forall x. P x ==> x < abs a + abs (i N) + &1) [sufficient5] by MP_TAC (REAL_ARITH `!x v. x < abs(v) + abs(x) + &1`), sufficient6;
        ((forall x. (\z. P z /\ ~(z = i N)) x ==> (exists n. n < N /\ x = i n))
         ==> (forall x. (\z. P z /\ ~(z = i N)) x ==> x < a))
        ==> (forall x. P x ==> (exists n. n < SUC N /\ x = i n))
        ==> (forall x. P x ==> x < abs a + abs (i N) + &1) [sufficient4] by REWRITE_TAC [LT], sufficient5;
      qed by MATCH_MP_TAC, sufficient4, given_fact;
    qed by MATCH_MP_TAC, sufficient3, fact;
  end;
  forall N P.
      exists a.
          (forall x. P x ==> (exists n. n < N /\ x = i n))
          ==> (forall x. P x ==> x < a) [sufficient] by INDUCT_TAC, base, step;
qed by ONCE_REWRITE_TAC [RIGHT_IMP_EXISTS_THM], sufficient;
|miz}));;

let POLY_ROOTS_FINITE = Miz3_inline.prove
 (`!p. ~(poly p = poly []) <=>
       ?N i. !x. (poly p(x) = &0) ==> ?n:num. n < N /\ (x = i n)`,
  ("@binding:Library/poly.ml:508:4:POLY_ROOTS_FINITE:0", {miz|!(p:(real)list). (((((=) :bool->bool->bool)
  (((~) :bool->bool)
   ((((=) :(real->real)->(real->real)->bool)
     ((poly :(real)list->real->real) (p :(real)list)))
    ((poly :(real)list->real->real) (NIL :(real)list)))))
 (((?) :(num->bool)->bool)
  (\(N :num).
   (((?) :((num->real)->bool)->bool)
    (\(i :num->real).
     (((!) :(real->bool)->bool)
      (\(x :real).
       ((((==>) :bool->bool->bool)
         ((((=) :real->real->bool)
           (((poly :(real)list->real->real) (p :(real)list)) (x :real)))
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
        (((?) :(num->bool)->bool)
         (\(n :num).
          ((((/\) :bool->bool->bool)
            ((((<) :num->num->bool) (n :num)) (N :num)))
           ((((=) :real->real->bool) (x :real))
            ((i :num->real) (n :num)))))))))))))))
proof
  let p be (real)list;
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :(real->real)->(real->real)->bool)
       ((poly :(real)list->real->real) (p :(real)list)))
      ((poly :(real)list->real->real) (NIL :(real)list)))))
   (((?) :(num->bool)->bool)
    (\(N :num).
     (((?) :((num->real)->bool)->bool)
      (\(i :num->real).
       (((!) :(real->bool)->bool)
        (\(x :real).
         ((((==>) :bool->bool->bool)
           ((((=) :real->real->bool)
             (((poly :(real)list->real->real) (p :(real)list)) (x :real)))
            ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
          (((?) :(num->bool)->bool)
           (\(n :num).
            ((((/\) :bool->bool->bool)
              ((((<) :num->num->bool) (n :num)) (N :num)))
             ((((=) :real->real->bool) (x :real))
              ((i :num->real) (n :num)))))))))))))) [forward] by REWRITE_TAC [POLY_ROOTS_FINITE_LEMMA];
  ((((==>) :bool->bool->bool)
    (((?) :(num->bool)->bool)
     (\(N :num).
      (((?) :((num->real)->bool)->bool)
       (\(i :num->real).
        (((!) :(real->bool)->bool)
         (\(x :real).
          ((((==>) :bool->bool->bool)
            ((((=) :real->real->bool)
              (((poly :(real)list->real->real) (p :(real)list))
               (x :real)))
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((/\) :bool->bool->bool)
               ((((<) :num->num->bool) (n :num)) (N :num)))
              ((((=) :real->real->bool) (x :real))
               ((i :num->real) (n :num))))))))))))))
   (((~) :bool->bool)
    ((((=) :(real->real)->(real->real)->bool)
      ((poly :(real)list->real->real) (p :(real)list)))
     ((poly :(real)list->real->real) (NIL :(real)list))))) [backward]
  proof
    (((!) :(num->bool)->bool)
     (\(N :num).
      (((!) :((num->real)->bool)->bool)
       (\(i :num->real).
        ((((==>) :bool->bool->bool)
          (((!) :(real->bool)->bool)
           (\(x :real).
            ((((==>) :bool->bool->bool)
              ((((=) :real->real->bool)
                (((poly :(real)list->real->real) (p :(real)list))
                 (x :real)))
               ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
             (((?) :(num->bool)->bool)
              (\(n :num).
               ((((/\) :bool->bool->bool)
                 ((((<) :num->num->bool) (n :num)) (N :num)))
                ((((=) :real->real->bool) (x :real))
                 ((i :num->real) (n :num))))))))))
         (((?) :(real->bool)->bool)
          (\(x :real).
           (((~) :bool->bool)
            ((((=) :real->real->bool)
              (((poly :(real)list->real->real) (p :(real)list)) (x :real)))
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))))))) [sufficient]
    proof
      ((((==>) :bool->bool->bool)
        (((!) :((num->real)->bool)->bool)
         (\(i :num->real).
          (((!) :(num->bool)->bool)
           (\(N :num).
            ((((==>) :bool->bool->bool)
              (((!) :(real->bool)->bool)
               (\(x :real).
                ((((==>) :bool->bool->bool)
                  ((\(x :real).
                    ((((=) :real->real->bool)
                      (((poly :(real)list->real->real) (p :(real)list))
                       (x :real)))
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) (_0 :num))))) (x :real)))
                 (((?) :(num->bool)->bool)
                  (\(n :num).
                   ((((/\) :bool->bool->bool)
                     ((((<) :num->num->bool) (n :num)) (N :num)))
                    ((((=) :real->real->bool) (x :real))
                     ((i :num->real) (n :num))))))))))
             (((?) :(real->bool)->bool)
              (\(a :real).
               (((!) :(real->bool)->bool)
                (\(x :real).
                 ((((==>) :bool->bool->bool)
                   ((\(x :real).
                     ((((=) :real->real->bool)
                       (((poly :(real)list->real->real) (p :(real)list))
                        (x :real)))
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num) (_0 :num))))) (x :real)))
                  (((real_lt :real->real->bool) (x :real)) (a :real)))))))))))))
       (((!) :(num->bool)->bool)
        (\(N :num).
         (((!) :((num->real)->bool)->bool)
          (\(i :num->real).
           ((((==>) :bool->bool->bool)
             (((!) :(real->bool)->bool)
              (\(x :real).
               ((((==>) :bool->bool->bool)
                 ((((=) :real->real->bool)
                   (((poly :(real)list->real->real) (p :(real)list))
                    (x :real)))
                  ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
                (((?) :(num->bool)->bool)
                 (\(n :num).
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool) (n :num)) (N :num)))
                   ((((=) :real->real->bool) (x :real))
                    ((i :num->real) (n :num))))))))))
            (((?) :(real->bool)->bool)
             (\(x :real).
              (((~) :bool->bool)
               ((((=) :real->real->bool)
                 (((poly :(real)list->real->real) (p :(real)list)) (x :real)))
                ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))))))))) [sufficient2] by (REWRITE_TAC [] THEN MESON_TAC [REAL_LT_REFL]);
    qed by MP_TAC
      (GENL [parse_term "i:num->real"; parse_term "N:num"]
         (SPECL
            [parse_term "i:num->real";
            parse_term "N:num";
            parse_term "\\x. poly p x = &0"] FINITE_LEMMA)), sufficient2;
  qed by REWRITE_TAC [FUN_EQ_THM; LEFT_IMP_EXISTS_THM; NOT_FORALL_THM; poly], sufficient;
qed by EQ_TAC, forward, backward;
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
  ("@binding:Library/poly.ml:538:4:POLY_ENTIRE:0", {miz|(forall p q.
    poly (p ** q) = poly [] <=> poly p = poly [] \/ poly q = poly [])
proof
  let p q be (real)list;
  (poly (p ** q) = poly [] ==> poly p = poly [] \/ poly q = poly []) [forward] by MESON_TAC [POLY_ENTIRE_LEMMA];
  (poly p = poly [] \/ poly q = poly [] ==> poly (p ** q) = poly []) [backward]
  proof
    (forall x. poly p x = poly [] x) \/ (forall x. poly q x = poly [] x)
    ==> (forall x. poly p x * poly q x = poly [] x) [sufficient]
    proof
      now [first]
        assume forall x. poly p x = poly [] x [hyp];
        thus forall x. poly p x * poly q x = poly [] x by ASM_REWRITE_TAC [REAL_MUL_RZERO; REAL_MUL_LZERO; poly], hyp;
      end;
      now [second]
        assume forall x. poly q x = poly [] x [hyp2];
        thus forall x. poly p x * poly q x = poly [] x by ASM_REWRITE_TAC [REAL_MUL_RZERO; REAL_MUL_LZERO; poly], hyp2;
      end;
    qed by STRIP_TAC, first, second;
  qed by REWRITE_TAC [FUN_EQ_THM; POLY_MUL], sufficient;
qed by EQ_TAC, forward, backward;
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
  ("@binding:Library/poly.ml:561:4:POLY_EXP_EQ_0:0", {miz|forall p n.
    poly (poly_exp p n) = poly [] <=> poly p = poly [] /\ ~(n = 0)
proof
  let p be (real)list;
  let n be num;
  now [sufficient4]
    let x be real;
    thus poly (poly_exp p n) x = &0 <=> poly p x = &0 /\ ~(n = 0)
    proof
      poly (poly_exp p 0) x = &0 <=> poly p x = &0 /\ ~(0 = 0) [base] by REWRITE_TAC
        [poly_exp;
        poly;
        REAL_MUL_RZERO;
        REAL_ADD_RID;
        REAL_OF_NUM_EQ;
        ARITH;
        NOT_SUC];
      now [step]
        let n be num;
        assume poly (poly_exp p n) x = &0 <=> poly p x = &0 /\ ~(n = 0) [hyp];
        thus poly (poly_exp p (SUC n)) x = &0 <=> poly p x = &0 /\ ~(SUC n = 0)
        proof
          poly (p ** poly_exp p n) x = &0 <=> poly p x = &0 [sufficient6] by (ASM_REWRITE_TAC [POLY_MUL; poly; REAL_ENTIRE] THEN CONV_TAC TAUT), hyp;
        qed by REWRITE_TAC
          [poly_exp;
          poly;
          REAL_MUL_RZERO;
          REAL_ADD_RID;
          REAL_OF_NUM_EQ;
          ARITH;
          NOT_SUC], sufficient6;
      end;
      forall n. poly (poly_exp p n) x = &0 <=> poly p x = &0 /\ ~(n = 0) [sufficient5] by INDUCT_TAC, base, step;
    qed by SPEC_TAC (`n:num`, `n:num`), sufficient5;
  end;
  (\x. poly (poly_exp p n) x = &0) = (\x. poly p x = &0 /\ ~(n = 0)) [sufficient3] by ABS_TAC, sufficient4;
  (forall x. poly (poly_exp p n) x = &0) <=>
  (forall x. poly p x = &0 /\ ~(n = 0)) [sufficient2] by AP_TERM_TAC, sufficient3;
  (forall x. poly (poly_exp p n) x = &0) <=>
  (forall x. poly p x = &0) /\ ~(n = 0) [sufficient] by REWRITE_TAC [LEFT_AND_FORALL_THM], sufficient2;
qed by REWRITE_TAC [FUN_EQ_THM; poly], sufficient;
|miz}));;

let POLY_PRIME_EQ_0 = Miz3_inline.prove
 (`!a. ~(poly [a ; &1] = poly [])`,
  ("@binding:Library/poly.ml:571:4:POLY_PRIME_EQ_0:0", {miz|forall a. ~(poly [a; &1] = poly [])
proof
  let a be real;
  ~(forall x. a + x * (&1 + x * &0) = &0) [sufficient] by (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "&1 - a"))) THEN REAL_ARITH_TAC);
qed by REWRITE_TAC [FUN_EQ_THM; poly], sufficient;
|miz}));;

let POLY_EXP_PRIME_EQ_0 = Miz3_inline.prove
 (`!a n. ~(poly ([a ; &1] exp n) = poly [])`,
  ("@binding:Library/poly.ml:577:4:POLY_EXP_PRIME_EQ_0:0", {miz|forall a n. ~(poly (poly_exp [a; &1] n) = poly []) by MESON_TAC [POLY_EXP_EQ_0; POLY_PRIME_EQ_0];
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
                 (poly:(real)list->real->real) (t:(real)list) (x:real) =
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
  ("@binding:Library/poly.ml:615:4:POLY_DIFF_AUX_ISZERO:0", {miz|forall p n.
    ALL (\c. c = &0) (poly_diff_aux (SUC n) p) <=> ALL (\c. c = &0) p
proof
  set P = (\p:(real)list. forall n.
    ALL (\c. c = &0) (poly_diff_aux (SUC n) p) <=> ALL (\c. c = &0) p);
  (P []) [empty] by SIMP_TAC, poly_diff_aux;
  now [step]
    let h be real;
    let t be (real)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ALL, NOT_SUC, REAL_ENTIRE, REAL_OF_NUM_EQ, poly_diff_aux, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let POLY_DIFF_ISZERO = Miz3_inline.prove
 (`!p. (poly (diff p) = poly []) ==> ?h. poly p = poly [h]`,
  ("@binding:Library/poly.ml:621:4:POLY_DIFF_ISZERO:0", {miz|forall p.
    poly (poly_diff p) = poly [] ==> (exists h. poly p = poly [h])
proof
  ALL (\c. c = &0) (poly_diff []) ==> (exists h. poly [] = poly [h]) [base]
  proof
    (exists h. poly [] = poly [h]) [sufficient2]
    proof
      take &0;
    qed by (REWRITE_TAC [FUN_EQ_THM; poly] THEN REAL_ARITH_TAC);
  qed by ASM_REWRITE_TAC [POLY_DIFF_CLAUSES; ALL], sufficient2;
  now [step]
    let h be real;
    let t be (real)list;
    assume ALL (\c. c = &0) (poly_diff t) ==> (exists h. poly t = poly [h]) [hyp];
    thus ALL (\c. c = &0) (poly_diff (CONS h t))
    ==> (exists h'. poly (CONS h t) = poly [h'])
    proof
      poly t = poly [] ==> (exists h'. poly (CONS h t) = poly [h']) [sufficient5]
      proof
        assume (poly t = poly []) [hyp2];
        take h;
      qed by ASM_REWRITE_TAC [poly; FUN_EQ_THM], hyp2;
      ALL (\c. c = &0) t ==> (exists h'. poly (CONS h t) = poly [h']) [sufficient4] by REWRITE_TAC [GSYM POLY_ZERO], sufficient5;
      ALL (\c. c = &0) (poly_diff_aux 1 t)
      ==> (exists h'. poly (CONS h t) = poly [h']) [sufficient3] by REWRITE_TAC [num_CONV `1`; POLY_DIFF_AUX_ISZERO], sufficient4;
    qed by ASM_REWRITE_TAC [POLY_DIFF_CLAUSES; ALL], hyp, sufficient3;
  end;
  forall p.
      ALL (\c. c = &0) (poly_diff p) ==> (exists h. poly p = poly [h]) [sufficient] by LIST_INDUCT_TAC, base, step;
qed by REWRITE_TAC [POLY_ZERO], sufficient;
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
  ("@binding:Library/poly.ml:642:4:POLY_DIFF_WELLDEF:0", {miz|forall p q. poly p = poly q ==> poly (poly_diff p) = poly (poly_diff q)
proof
  let p q be (real)list;
  assume poly p = poly q [hyp];
  (forall x. poly (poly_diff p) x + --poly (poly_diff q) x = &0)
  ==> (forall x. poly (poly_diff p) x = poly (poly_diff q) x) [sufficient3] by REWRITE_TAC [REAL_ARITH `(a + --b = &0) <=> (a = b)`];
  ((forall x. poly p x + poly (neg q) x = poly [] x)
   ==> (forall x.
            poly (poly_diff p) x + poly (neg (poly_diff q)) x = poly [] x))
  ==> (forall x. poly (poly_diff p) x = poly (poly_diff q) x) [sufficient2] by ASM_REWRITE_TAC [POLY_NEG; poly; REAL_ARITH `a + --a = &0`], hyp, sufficient3;
  (poly (p ++ neg q) = poly []
   ==> poly (poly_diff (p ++ neg q)) = poly [])
  ==> poly (poly_diff p) = poly (poly_diff q) [sufficient] by REWRITE_TAC [FUN_EQ_THM; POLY_DIFF_ADD; POLY_DIFF_NEG; POLY_ADD], sufficient2;
qed by MP_TAC (SPEC `p ++ neg(q)` POLY_DIFF_ZERO), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basics of divisibility.                                                   *)
(* ------------------------------------------------------------------------- *)

let divides = new_definition
  `p1 divides p2 <=> ?q. poly p2 = poly (p1 ** q)`;;

let POLY_PRIMES = Miz3_inline.prove
 (`!a p q. [a; &1] divides (p ** q) <=>
          [a; &1] divides p \/ [a; &1] divides q`,
  ("@binding:Library/poly.ml:656:4:POLY_PRIMES:0", {miz|forall a p q.
    poly_divides [a; &1] (p ** q) <=>
    poly_divides [a; &1] p \/ poly_divides [a; &1] q
proof
  let a be real;
  let p q be (real)list;
  (exists q'. forall x. poly p x * poly q x = (a + x) * poly q' x)
  ==> (exists q. forall x. poly p x = (a + x) * poly q x) \/
      (exists q'. forall x. poly q x = (a + x) * poly q' x) [forward]
  proof
    now [sufficient3]
      let r be (real)list;
      thus poly p (--a) * poly q (--a) = (a + --a) * poly r (--a)
      ==> (exists q. forall x. poly p x = (a + x) * poly q x) \/
          (exists q'. forall x. poly q x = (a + x) * poly q' x)
      proof
        now [first]
          assume poly p (--a) = &0 [hyp];
          thus (exists q. forall x. poly p x = (a + x) * poly q x) \/
          (exists q'. forall x. poly q x = (a + x) * poly q' x)
          proof
            exists q. forall x. poly p x = (a + x) * poly q x [sufficient5] by thenl_
              (then_
                 (then_ (POP_ASSUM ((o) MP_TAC (REWRITE_RULE [POLY_LINEAR_DIVIDES])))
                    (REWRITE_TAC [REAL_NEG_NEG]))
                 (DISCH_THEN
                    (DISJ_CASES_THEN2 SUBST_ALL_TAC
                       (X_CHOOSE_THEN `s:real list` SUBST_ALL_TAC))))
              [then_ (EXISTS_TAC `[]:real list`)
                 (REWRITE_TAC [poly; REAL_MUL_RZERO]);
              then_
                (then_ (then_ (EXISTS_TAC `s:real list`) GEN_TAC)
                   (REWRITE_TAC [POLY_MUL; poly])) REAL_ARITH_TAC], hyp;
          qed by DISJ1_TAC, hyp, sufficient5;
        end;
        now [second]
          assume poly q (--a) = &0 [hyp2];
          thus (exists q. forall x. poly p x = (a + x) * poly q x) \/
          (exists q'. forall x. poly q x = (a + x) * poly q' x)
          proof
            exists q'. forall x. poly q x = (a + x) * poly q' x [sufficient6] by thenl_
              (then_
                 (then_ (POP_ASSUM ((o) MP_TAC (REWRITE_RULE [POLY_LINEAR_DIVIDES])))
                    (REWRITE_TAC [REAL_NEG_NEG]))
                 (DISCH_THEN
                    (DISJ_CASES_THEN2 SUBST_ALL_TAC
                       (X_CHOOSE_THEN `s:real list` SUBST_ALL_TAC))))
              [then_ (EXISTS_TAC `[]:real list`)
                 (REWRITE_TAC [poly; REAL_MUL_RZERO]);
              then_
                (then_ (then_ (EXISTS_TAC `s:real list`) GEN_TAC)
                   (REWRITE_TAC [POLY_MUL; poly])) REAL_ARITH_TAC], hyp2;
          qed by DISJ2_TAC, hyp2, sufficient6;
        end;
        poly p (--a) = &0 \/ poly q (--a) = &0
        ==> (exists q. forall x. poly p x = (a + x) * poly q x) \/
            (exists q'. forall x. poly q x = (a + x) * poly q' x) [sufficient4] by DISCH_THEN DISJ_CASES_TAC, first, second;
      qed by REWRITE_TAC [REAL_ENTIRE; GSYM real_sub; REAL_SUB_REFL; REAL_MUL_LZERO], sufficient4;
    end;
  qed by DISCH_THEN
    (X_CHOOSE_THEN `r:real list`
       ((o) MP_TAC (SPEC `--a`))), sufficient3;
  (exists q. forall x. poly p x = (a + x) * poly q x) \/
  (exists q'. forall x. poly q x = (a + x) * poly q' x)
  ==> (exists q'. forall x. poly p x * poly q x = (a + x) * poly q' x) [backward]
  proof
    now [first2]
      let s be (real)list;
      assume forall x. poly p x = (a + x) * poly s x [hyp3];
      thus exists q'. forall x. poly p x * poly q x = (a + x) * poly q' x
      proof
        exists q'.
            forall x. ((a + x) * poly s x) * poly q x = (a + x) * poly q' x [sufficient7]
        proof
          take s ** q;
          let x be real;
        qed by (REWRITE_TAC [POLY_MUL] THEN REAL_ARITH_TAC), hyp3;
      qed by ASM_REWRITE_TAC [], hyp3, sufficient7;
    end;
    now [second2]
      let s be (real)list;
      assume forall x. poly q x = (a + x) * poly s x [hyp4];
      thus exists q'. forall x. poly p x * poly q x = (a + x) * poly q' x
      proof
        exists q'.
            forall x. poly p x * (a + x) * poly s x = (a + x) * poly q' x [sufficient8]
        proof
          take p ** s;
          let x be real;
        qed by (REWRITE_TAC [POLY_MUL] THEN REAL_ARITH_TAC), hyp4;
      qed by ASM_REWRITE_TAC [], hyp4, sufficient8;
    end;
  qed by DISCH_THEN (DISJ_CASES_THEN (X_CHOOSE_TAC `s:real list`)), first2, second2;
  (exists q'. forall x. poly p x * poly q x = (a + x) * poly q' x) <=>
  (exists q. forall x. poly p x = (a + x) * poly q x) \/
  (exists q'. forall x. poly q x = (a + x) * poly q' x) [sufficient2] by EQ_TAC, forward, backward;
  (exists q'.
       forall x.
           poly p x * poly q x = (a + x * (&1 + x * &0)) * poly q' x) <=>
  (exists q. forall x. poly p x = (a + x * (&1 + x * &0)) * poly q x) \/
  (exists q'. forall x. poly q x = (a + x * (&1 + x * &0)) * poly q' x) [sufficient] by REWRITE_TAC [REAL_MUL_RZERO; REAL_ADD_RID; REAL_MUL_RID], sufficient2;
qed by REWRITE_TAC [divides; POLY_MUL; FUN_EQ_THM; poly], sufficient;
|miz}));;

let POLY_DIVIDES_REFL = Miz3_inline.prove
 (`!p. p divides p`,
  ("@binding:Library/poly.ml:676:4:POLY_DIVIDES_REFL:0", {miz|forall p. poly_divides p p
proof
  let p be (real)list;
  exists q. poly p = poly (p ** q) [sufficient]
  proof
    take ([&1]);
  qed by (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; poly] THEN REAL_ARITH_TAC);
qed by REWRITE_TAC [divides], sufficient;
|miz}));;

let POLY_DIVIDES_TRANS = Miz3_inline.prove
 (`!p q r. p divides q /\ q divides r ==> p divides r`,
  ("@binding:Library/poly.ml:681:4:POLY_DIVIDES_TRANS:0", {miz|forall p q r. poly_divides p q /\ poly_divides q r ==> poly_divides p r
proof
  let p q r be (real)list;
  (exists q'. poly r = poly (q ** q'))
  ==> (exists q'. poly q = poly (p ** q'))
  ==> (exists q. poly r = poly (p ** q)) [sufficient2]
  proof
    assume exists q'. poly r = poly (q ** q') [given];
    consider s such that poly r = poly (q ** s) [given_fact] by MESON_TAC, given;
    assume exists q'. poly q = poly (p ** q') [given2];
    consider t such that poly q = poly (p ** t) [given_fact2] by MESON_TAC, given2;
    take t ** s;
  qed by ASM_REWRITE_TAC [FUN_EQ_THM; POLY_MUL; REAL_MUL_ASSOC], given_fact, given_fact2;
  (exists q'. poly q = poly (p ** q')) /\
  (exists q'. poly r = poly (q ** q'))
  ==> (exists q. poly r = poly (p ** q)) [sufficient] by DISCH_THEN (CONJUNCTS_THEN MP_TAC), sufficient2;
qed by REWRITE_TAC [divides], sufficient;
|miz}));;

let POLY_DIVIDES_EXP = Miz3_inline.prove
 (`!p m n. m <= n ==> (p exp m) divides (p exp n)`,
  ("@binding:Library/poly.ml:690:4:POLY_DIVIDES_EXP:0", {miz|forall p m n. m <= n ==> poly_divides (poly_exp p m) (poly_exp p n)
proof
  let p be (real)list;
  let m n be num;
  now [sufficient2]
    let d be num;
    thus poly_divides (poly_exp p m) (poly_exp p (m + d))
    proof
      poly_divides (poly_exp p m) (poly_exp p (m + 0)) [base] by REWRITE_TAC [ADD_CLAUSES; POLY_DIVIDES_REFL];
      now [step]
        let d be num;
        assume poly_divides (poly_exp p m) (poly_exp p (m + d)) [hyp];
        thus poly_divides (poly_exp p m) (poly_exp p (m + SUC d))
        proof
          exists q.
              poly_divides (poly_exp p m) q /\
              poly_divides q (poly_exp p (SUC (m + d))) [sufficient5]
          proof
            take poly_exp p (m + d);
            exists q.
                poly (poly_exp p (SUC (m + d))) = poly (poly_exp p (m + d) ** q) [sufficient7]
            proof
              take p;
            qed by (REWRITE_TAC [poly_exp; FUN_EQ_THM; POLY_MUL] THEN REAL_ARITH_TAC), hyp;
            poly_divides (poly_exp p (m + d)) (poly_exp p (SUC (m + d))) [sufficient6] by REWRITE_TAC [divides], sufficient7;
          qed by ASM_REWRITE_TAC [], hyp, sufficient6;
          poly_divides (poly_exp p m) (poly_exp p (SUC (m + d))) [sufficient4] by MATCH_MP_TAC POLY_DIVIDES_TRANS, sufficient5;
        qed by REWRITE_TAC [ADD_CLAUSES; POLY_DIVIDES_REFL], sufficient4;
      end;
      forall d. poly_divides (poly_exp p m) (poly_exp p (m + d)) [sufficient3] by INDUCT_TAC, base, step;
    qed by SPEC_TAC (`d:num`, `d:num`), sufficient3;
  end;
  (exists d. n = m + d) ==> poly_divides (poly_exp p m) (poly_exp p n) [sufficient] by DISCH_THEN (X_CHOOSE_THEN `d:num` SUBST1_TAC), sufficient2;
qed by REWRITE_TAC [LE_EXISTS], sufficient;
|miz}));;

let POLY_EXP_DIVIDES = Miz3_inline.prove
 (`!p q m n. (p exp n) divides q /\ m <= n ==> (p exp m) divides q`,
  ("@binding:Library/poly.ml:702:4:POLY_EXP_DIVIDES:0", {miz|forall p q m n.
    poly_divides (poly_exp p n) q /\ m <= n
    ==> poly_divides (poly_exp p m) q by MESON_TAC [POLY_DIVIDES_TRANS; POLY_DIVIDES_EXP];
|miz}));;

let POLY_DIVIDES_ADD = Miz3_inline.prove
 (`!p q r. p divides q /\ p divides r ==> p divides (q ++ r)`,
  ("@binding:Library/poly.ml:706:4:POLY_DIVIDES_ADD:0", {miz|forall p q r.
    poly_divides p q /\ poly_divides p r ==> poly_divides p (q ++ r)
proof
  let p q r be (real)list;
  (exists q. poly r = poly (p ** q))
  ==> (exists q'. poly q = poly (p ** q'))
  ==> (exists q'. poly (q ++ r) = poly (p ** q')) [sufficient2]
  proof
    assume exists q. poly r = poly (p ** q) [given];
    consider s such that poly r = poly (p ** s) [given_fact] by MESON_TAC, given;
    assume exists q'. poly q = poly (p ** q') [given2];
    consider t such that poly q = poly (p ** t) [given_fact2] by MESON_TAC, given2;
    take t ++ s;
  qed by (ASM_REWRITE_TAC [FUN_EQ_THM; POLY_ADD; POLY_MUL] THEN REAL_ARITH_TAC), given_fact, given_fact2;
  (exists q'. poly q = poly (p ** q')) /\
  (exists q. poly r = poly (p ** q))
  ==> (exists q'. poly (q ++ r) = poly (p ** q')) [sufficient] by DISCH_THEN (CONJUNCTS_THEN MP_TAC), sufficient2;
qed by REWRITE_TAC [divides], sufficient;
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
  ("@binding:Library/poly.ml:729:4:POLY_DIVIDES_SUB2:0", {miz|forall p q r.
    poly_divides p r /\ poly_divides p (q ++ r) ==> poly_divides p q
proof
  let p q r be (real)list;
  assume poly_divides p r /\ poly_divides p (q ++ r) [hyp];
  exists q'. poly_divides p q' /\ poly_divides p (q' ++ q) [sufficient]
  proof
    take r;
    (exists q'. forall x. poly q x + poly r x = poly p x * poly q' x)
    ==> (exists q'. forall x. poly r x + poly q x = poly p x * poly q' x) [sufficient4]
    proof
      assume exists q'. forall x. poly q x + poly r x = poly p x * poly q' x [given];
      consider s such that forall x. poly q x + poly r x = poly p x * poly s x [given_fact] by MESON_TAC, given;
      take s;
      let x be real;
      poly q x + poly r x = poly p x * poly s x [fact] by SPEC `x:real`, given_fact;
      poly q x + poly r x = poly p x * poly s x
      ==> poly r x + poly q x = poly p x * poly s x [sufficient5] by REAL_ARITH_TAC, hyp;
    qed by MATCH_MP_TAC, sufficient5, fact;
    poly_divides p (q ++ r) ==> poly_divides p (r ++ q) [sufficient3] by REWRITE_TAC [divides; POLY_ADD; FUN_EQ_THM; POLY_MUL], sufficient4;
    poly_divides p (r ++ q) [sufficient2] by MATCH_MP_TAC, sufficient3, hyp;
  qed by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MATCH_MP_TAC POLY_DIVIDES_SUB, sufficient;
|miz}));;

let POLY_DIVIDES_ZERO = Miz3_inline.prove
 (`!p q. (poly p = poly []) ==> q divides p`,
  ("@binding:Library/poly.ml:740:4:POLY_DIVIDES_ZERO:0", {miz|forall p q. poly p = poly [] ==> poly_divides q p
proof
  let p q be (real)list;
  assume (poly p = poly []) [hyp];
  exists q'. poly p = poly (q ** q') [sufficient]
  proof
    take ([] :(real)list);
  qed by ASM_REWRITE_TAC [FUN_EQ_THM; POLY_MUL; poly; REAL_MUL_RZERO], hyp;
qed by REWRITE_TAC [divides], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* At last, we can consider the order of a root.                             *)
(* ------------------------------------------------------------------------- *)

let POLY_ORDER_EXISTS = Miz3_inline.prove
 (`!a d. !p. (LENGTH p = d) /\ ~(poly p = poly [])
             ==> ?n. ([--a; &1] exp n) divides p /\
                     ~(([--a; &1] exp (SUC n)) divides p)`,
  ("@binding:Library/poly.ml:750:4:POLY_ORDER_EXISTS:0", {miz|forall a d p.
    LENGTH p = d /\ ~(poly p = poly [])
    ==> (exists n.
             poly_divides (poly_exp [--a; &1] n) p /\
             ~poly_divides (poly_exp [--a; &1] (SUC n)) p)
proof
  let a be real;
  now [sufficient]
    let mulexp be num->(real)list->(real)list->(real)list;
    assume forall p q. mulexp 0 p q = q [hyp];
    assume forall p q n. mulexp (SUC n) p q = p ** mulexp n p q [hyp2];
    thus forall d p.
        LENGTH p = d /\ ~(poly p = poly [])
        ==> (exists n.
                 poly_divides (poly_exp [--a; &1] n) p /\
                 ~poly_divides (poly_exp [--a; &1] (SUC n)) p)
    proof
      forall d p.
          LENGTH p = d /\ ~(poly p = poly [])
          ==> (exists n q. p = mulexp n [--a; &1] q /\ ~(poly q a = &0)) [first]
      proof
        forall p.
            LENGTH p = 0 /\ ~(poly p = poly [])
            ==> (exists n q. p = mulexp n [--a; &1] q /\ ~(poly q a = &0)) [base] by (REWRITE_TAC [LENGTH_EQ_NIL] THEN MESON_TAC []), hyp, hyp2;
        now [step]
          let d be num;
          assume forall p.
              LENGTH p = d /\ ~(poly p = poly [])
              ==> (exists n q. p = mulexp n [--a; &1] q /\ ~(poly q a = &0)) [hyp3];
          thus forall p.
              LENGTH p = SUC d /\ ~(poly p = poly [])
              ==> (exists n q. p = mulexp n [--a; &1] q /\ ~(poly q a = &0))
          proof
            let p be (real)list;
            cases;
            suppose poly p a = &0 [case_hyp];
              assume LENGTH p = SUC d /\ ~(poly p = poly []) [hyp4];
              LENGTH p = SUC d [part] by MESON_TAC, hyp4;
              ~(poly p = poly []) [part2] by MESON_TAC, hyp4;
              p = [] ==> (exists n q. p = mulexp n [--a; &1] q /\ ~(poly q a = &0)) [first2] by ASM_MESON_TAC [], hyp, hyp2, hyp3, part, part2;
              (exists q. p = [--a; &1] ** q)
              ==> (exists n q. p = mulexp n [--a; &1] q /\ ~(poly q a = &0)) [second]
              proof
                now [sufficient4]
                  let q be (real)list;
                  assume LENGTH ([--a; &1] ** q) = SUC d [hyp5];
                  assume ~(poly ([--a; &1] ** q) = poly []) [hyp6];
                  thus exists n q'.
                      [--a; &1] ** q = mulexp n [--a; &1] q' /\ ~(poly q' a = &0)
                  proof
                    now [sufficient7]
                      assume LENGTH q = d [hyp7];
                      assume ~(poly [--a; &1] = poly []) /\ ~(poly q = poly []) [hyp8];
                      thus (LENGTH q = d /\ ~(poly q = poly [])
                       ==> (exists n q'. q = mulexp n [--a; &1] q' /\ ~(poly q' a = &0)))
                      ==> (exists n q'.
                               [--a; &1] ** q = mulexp n [--a; &1] q' /\ ~(poly q' a = &0))
                      proof
                        now [sufficient9]
                          let n be num;
                          let s be (real)list;
                          assume q = mulexp n [--a; &1] s [hyp9];
                          assume ~(poly s a = &0) [hyp10];
                          thus exists n q'.
                              [--a; &1] ** q = mulexp n [--a; &1] q' /\ ~(poly q' a = &0)
                          proof
                            take SUC n;
                            take s;
                          qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp7, hyp8, hyp9, hyp10;
                        end;
                        (exists n q'. q = mulexp n [--a; &1] q' /\ ~(poly q' a = &0))
                        ==> (exists n q'.
                                 [--a; &1] ** q = mulexp n [--a; &1] q' /\ ~(poly q' a = &0)) [sufficient8] by DISCH_THEN
                          (X_CHOOSE_THEN `n:num`
                             (X_CHOOSE_THEN `s:real list` STRIP_ASSUME_TAC)), hyp, hyp2, hyp7, hyp8, sufficient9;
                      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp7, hyp8, sufficient8;
                    end;
                    (LENGTH q = d /\ ~(poly q = poly [])
                     ==> (exists n q'. q = mulexp n [--a; &1] q' /\ ~(poly q' a = &0)))
                    ==> (exists n q'.
                             [--a; &1] ** q = mulexp n [--a; &1] q' /\ ~(poly q' a = &0)) [sufficient6] by RULE_ASSUM_TAC
                      (REWRITE_RULE [POLY_LENGTH_MUL; POLY_ENTIRE; DE_MORGAN_THM; SUC_INJ]), hyp, hyp2, hyp5, hyp6, sufficient7;
                    (forall p.
                         LENGTH p = d /\ ~(poly p = poly [])
                         ==> (exists n q. p = mulexp n [--a; &1] q /\ ~(poly q a = &0)))
                    ==> (exists n q'.
                             [--a; &1] ** q = mulexp n [--a; &1] q' /\ ~(poly q' a = &0)) [sufficient5] by DISCH_THEN ((o) MP_TAC (SPEC `q:real list`)), hyp, hyp2, hyp5, hyp6, sufficient6;
                  qed by MATCH_MP_TAC, sufficient5, hyp3;
                end;
              qed by DISCH_THEN (X_CHOOSE_THEN `q:real list` SUBST_ALL_TAC), hyp, hyp2, hyp3, part, part2, sufficient4;
              p = [] \/ (exists q. p = [--a; &1] ** q)
              ==> (exists n q. p = mulexp n [--a; &1] q /\ ~(poly q a = &0)) [sufficient3] by DISCH_THEN (DISJ_CASES_THEN MP_TAC), hyp, hyp2, hyp3, part, part2, first2, second;
              poly p a = &0
              ==> (exists n q. p = mulexp n [--a; &1] q /\ ~(poly q a = &0)) [sufficient2] by DISCH_THEN ((o) MP_TAC (REWRITE_RULE [POLY_LINEAR_DIVIDES])), hyp, hyp2, hyp3, part, part2, sufficient3;
            qed by MATCH_MP_TAC, sufficient2, case_hyp;
            suppose ~(poly p a = &0) [case_hyp2];
              assume LENGTH p = SUC d /\ ~(poly p = poly []) [hyp11];
              LENGTH p = SUC d [part3] by MESON_TAC, hyp11;
              ~(poly p = poly []) [part4] by MESON_TAC, hyp11;
              take 0;
              take p;
            qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, case_hyp2, part3, part4;
          end;
        end;
      qed by INDUCT_TAC, base, step;
      (forall d p.
           LENGTH p = d /\ ~(poly p = poly [])
           ==> (exists n q. p = mulexp n [--a; &1] q /\ ~(poly q a = &0)))
      ==> (forall d p.
               LENGTH p = d /\ ~(poly p = poly [])
               ==> (exists n.
                        poly_divides (poly_exp [--a; &1] n) p /\
                        ~poly_divides (poly_exp [--a; &1] (SUC n)) p)) [second2]
      proof
        assume forall d p.
            LENGTH p = d /\ ~(poly p = poly [])
            ==> (exists n q. p = mulexp n [--a; &1] q /\ ~(poly q a = &0)) [hyp12];
        let d be num;
        let p be (real)list;
        now [sufficient11]
          let n be num;
          let s be (real)list;
          assume p = mulexp n [--a; &1] s [hyp13];
          assume ~(poly s a = &0) [hyp14];
          thus exists n.
              poly_divides (poly_exp [--a; &1] n) p /\
              ~poly_divides (poly_exp [--a; &1] (SUC n)) p
          proof
            (exists q.
                 poly (mulexp n [--a; &1] s) = poly (poly_exp [--a; &1] n ** q)) /\
            ~(exists q.
                  poly (mulexp n [--a; &1] s) =
                  poly (poly_exp [--a; &1] (SUC n) ** q)) [sufficient14]
            proof
              thus exists q.
                  poly (mulexp n [--a; &1] s) = poly (poly_exp [--a; &1] n ** q)
              proof
                take s;
                poly (mulexp 0 [--a; &1] s) = poly (poly_exp [--a; &1] 0 ** s) [base3] by (ASM_REWRITE_TAC [poly_exp; FUN_EQ_THM; POLY_MUL; poly] THEN REAL_ARITH_TAC), hyp, hyp2, hyp12, hyp13, hyp14;
                now [step3]
                  let n' be num;
                  assume poly (mulexp n' [--a; &1] s) = poly (poly_exp [--a; &1] n' ** s) [hyp16];
                  thus poly (mulexp (SUC n') [--a; &1] s) =
                  poly (poly_exp [--a; &1] (SUC n') ** s) by (ASM_REWRITE_TAC [poly_exp; FUN_EQ_THM; POLY_MUL; poly] THEN REAL_ARITH_TAC), hyp, hyp2, hyp12, hyp13, hyp14, hyp16;
                end;
                forall n.
                    poly (mulexp n [--a; &1] s) = poly (poly_exp [--a; &1] n ** s) [sufficient28] by INDUCT_TAC, base3, step3;
              qed by SPEC_TAC (`n:num`, `n:num`), hyp, hyp2, hyp12, hyp13, hyp14, sufficient28;
              thus ~(exists q.
                    poly (mulexp n [--a; &1] s) =
                    poly (poly_exp [--a; &1] (SUC n) ** q))
              proof
                now [sufficient15]
                  let r be (real)list;
                  thus poly (mulexp n [--a; &1] s) = poly (poly_exp [--a; &1] (SUC n) ** r)
                  ==> false
                  proof
                    poly (mulexp 0 [--a; &1] s) = poly (poly_exp [--a; &1] (SUC 0) ** r)
                    ==> false [base2]
                    proof
                      poly (poly_exp [--a; &1] (SUC 0) ** r) a = &0 [sufficient21] by (REWRITE_TAC [poly; poly_exp; POLY_MUL] THEN REAL_ARITH_TAC), hyp, hyp2, hyp12, hyp13;
                      poly s = poly (poly_exp [--a; &1] (SUC 0) ** r) ==> poly s a = &0 [sufficient20] by DISCH_THEN SUBST1_TAC, hyp, hyp2, hyp12, hyp13, sufficient21;
                      ~ ~(poly s = poly (poly_exp [--a; &1] (SUC 0) ** r))
                      ==> ~ ~(poly s a = &0) [sufficient19] by REWRITE_TAC [], sufficient20;
                      ~(poly s a = &0) ==> ~(poly s = poly (poly_exp [--a; &1] (SUC 0) ** r)) [sufficient18] by CONV_TAC CONTRAPOS_CONV, hyp, hyp2, hyp12, hyp13, sufficient19;
                      ~(poly s = poly (poly_exp [--a; &1] (SUC 0) ** r)) [sufficient17] by MATCH_MP_TAC, sufficient18, hyp14;
                    qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp12, hyp13, hyp14, sufficient17;
                    now [step2]
                      let n' be num;
                      assume poly (mulexp n' [--a; &1] s) = poly (poly_exp [--a; &1] (SUC n') ** r)
                      ==> false [hyp15];
                      thus poly (mulexp (SUC n') [--a; &1] s) =
                      poly (poly_exp [--a; &1] (SUC (SUC n')) ** r)
                      ==> false
                      proof
                        ~(poly [--a; &1] = poly []) /\
                        ~(poly (mulexp n' [--a; &1] s) =
                          poly (poly_exp [--a; &1] (SUC n') ** r)) [sufficient25]
                        proof
                          thus ~(poly [--a; &1] = poly [])
                          proof
                            poly [--a; &1] (a + &1) = poly [] (a + &1) ==> false [sufficient27] by (REWRITE_TAC [poly] THEN REAL_ARITH_TAC), hyp, hyp2, hyp12, hyp13, hyp14, hyp15;
                            ~(forall x. poly [--a; &1] x = poly [] x) [sufficient26] by DISCH_THEN ((o) MP_TAC (SPEC `a + &1`)), hyp, hyp2, hyp12, hyp13, hyp14, hyp15, sufficient27;
                          qed by REWRITE_TAC [FUN_EQ_THM], sufficient26;
                          thus ~(poly (mulexp n' [--a; &1] s) =
                            poly (poly_exp [--a; &1] (SUC n') ** r)) by (DISCH_THEN (ANTE_RES_THEN MP_TAC) THEN REWRITE_TAC []), hyp, hyp2, hyp12, hyp13, hyp14, hyp15;
                        end;
                        ~(poly [--a; &1] = poly [] \/
                          poly (mulexp n' [--a; &1] s) =
                          poly (poly_exp [--a; &1] (SUC n') ** r)) [sufficient24] by REWRITE_TAC [DE_MORGAN_THM], sufficient25;
                        ~(poly ([--a; &1] ** mulexp n' [--a; &1] s) =
                          poly (([--a; &1] ** poly_exp [--a; &1] (SUC n')) ** r)) [sufficient23] by REWRITE_TAC [GSYM POLY_MUL_ASSOC; POLY_MUL_LCANCEL], sufficient24;
                        ~(poly ([--a; &1] ** mulexp n' [--a; &1] s) =
                          poly (poly_exp [--a; &1] (SUC (SUC n')) ** r)) [sufficient22] by ONCE_REWRITE_TAC [poly_exp], sufficient23;
                      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp12, hyp13, hyp14, hyp15, sufficient22;
                    end;
                    forall n.
                        poly (mulexp n [--a; &1] s) =
                        poly (poly_exp [--a; &1] (SUC n) ** r)
                        ==> false [sufficient16] by INDUCT_TAC, base2, step2;
                  qed by SPEC_TAC (`n:num`, `n:num`), hyp, hyp2, hyp12, hyp13, hyp14, sufficient16;
                end;
              qed by DISCH_THEN (X_CHOOSE_THEN `r:real list` MP_TAC), hyp, hyp2, hyp12, hyp13, hyp14, sufficient15;
            end;
            poly_divides (poly_exp [--a; &1] n) (mulexp n [--a; &1] s) /\
            ~poly_divides (poly_exp [--a; &1] (SUC n)) (mulexp n [--a; &1] s) [sufficient13] by REWRITE_TAC [divides], sufficient14;
            poly_divides (poly_exp [--a; &1] n) p /\
            ~poly_divides (poly_exp [--a; &1] (SUC n)) p [sufficient12] by ASM_REWRITE_TAC [], hyp, hyp2, hyp12, hyp13, hyp14, sufficient13;
          qed by EXISTS_TAC `n:num`, hyp, hyp2, hyp12, hyp13, hyp14, sufficient12;
        end;
        (exists n q. p = mulexp n [--a; &1] q /\ ~(poly q a = &0))
        ==> (exists n.
                 poly_divides (poly_exp [--a; &1] n) p /\
                 ~poly_divides (poly_exp [--a; &1] (SUC n)) p) [sufficient10] by DISCH_THEN
          (X_CHOOSE_THEN `n:num`
             (X_CHOOSE_THEN `s:real list` STRIP_ASSUME_TAC)), hyp, hyp2, hyp12, sufficient11;
      qed by DISCH_THEN (ANTE_RES_THEN MP_TAC), hyp, hyp2, hyp12, sufficient10;
    qed by SUBGOAL_THEN
      `!d. !p. (LENGTH p = d) /\ ~(poly p = poly [])
               ==> ?n q. (p = mulexp (n:num) [--a; &1] q) /\
                         ~(poly q a = &0)`
      MP_TAC, hyp, hyp2, first, second2;
  end;
qed by (o) STRIP_ASSUME_TAC (prove_recursive_functions_exist num_RECURSION)
  `(!p q. mulexp 0 p q = q) /\
     (!p q n. mulexp (SUC n) p q = p ** (mulexp n p q))`, sufficient;
|miz}));;

let POLY_ORDER = Miz3_inline.prove
 (`!p a. ~(poly p = poly [])
         ==> ?!n. ([--a; &1] exp n) divides p /\
                      ~(([--a; &1] exp (SUC n)) divides p)`,
  ("@binding:Library/poly.ml:810:4:POLY_ORDER:0", {miz|!p a. (~(poly p = poly [])
==> (existsunique n.
         poly_divides (poly_exp [--a; &1] n) p /\
         ~poly_divides (poly_exp [--a; &1] (SUC n)) p)) by MESON_TAC [POLY_ORDER_EXISTS; POLY_EXP_DIVIDES; LE_SUC_LT; LT_CASES];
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
  ("@binding:Library/poly.ml:824:4:ORDER:0", {miz|forall p a n.
    poly_divides (poly_exp [--a; &1] n) p /\
    ~poly_divides (poly_exp [--a; &1] (SUC n)) p <=>
    n = order a p /\ ~(poly p = poly [])
proof
  let p be (real)list;
  let a be real;
  let n be num;
  now [forward]
    assume poly_divides (poly_exp [--a; &1] n) p /\
    ~poly_divides (poly_exp [--a; &1] (SUC n)) p [hyp];
    thus n =
    (@n.
         poly_divides (poly_exp [--a; &1] n) p /\
         ~poly_divides (poly_exp [--a; &1] (SUC n)) p) /\
    ~(poly p = poly [])
    proof
      ~(poly p = poly []) [fact]
      proof
        exists q. poly [] = poly (poly_exp [--a; &1] (SUC n) ** q) [sufficient8]
        proof
          take ([] :(real)list);
        qed by REWRITE_TAC [FUN_EQ_THM; POLY_MUL; poly; REAL_MUL_RZERO];
        poly p = poly []
        ==> (exists q. poly p = poly (poly_exp [--a; &1] (SUC n) ** q)) [sufficient7] by DISCH_THEN SUBST1_TAC, hyp, sufficient8;
        ~ ~(poly p = poly [])
        ==> ~ ~poly_divides (poly_exp [--a; &1] (SUC n)) p [sufficient6] by REWRITE_TAC [divides], sufficient7;
        ~poly_divides (poly_exp [--a; &1] (SUC n)) p ==> ~(poly p = poly []) [sufficient5] by CONV_TAC CONTRAPOS_CONV, hyp, sufficient6;
      qed by MATCH_MP_TAC, sufficient5, hyp;
      forall y.
          (\n.
               poly_divides (poly_exp [--a; &1] n) p /\
               ~poly_divides (poly_exp [--a; &1] (SUC n)) p)
          y <=>
          y = n [sufficient4] by (REWRITE_TAC [] THEN ASM_MESON_TAC [POLY_ORDER]), hyp, fact;
      (@n.
           poly_divides (poly_exp [--a; &1] n) p /\
           ~poly_divides (poly_exp [--a; &1] (SUC n)) p) =
      n [sufficient3] by MATCH_MP_TAC SELECT_UNIQUE, sufficient4;
      n =
      (@n.
           poly_divides (poly_exp [--a; &1] n) p /\
           ~poly_divides (poly_exp [--a; &1] (SUC n)) p) [sufficient2] by CONV_TAC SYM_CONV, hyp, fact, sufficient3;
    qed by ASM_REWRITE_TAC [], hyp, fact, sufficient2;
  end;
  now [backward]
    assume n =
    (@n.
         poly_divides (poly_exp [--a; &1] n) p /\
         ~poly_divides (poly_exp [--a; &1] (SUC n)) p) /\
    ~(poly p = poly []) [hyp2];
    thus poly_divides (poly_exp [--a; &1] n) p /\
    ~poly_divides (poly_exp [--a; &1] (SUC n)) p
    proof
      poly_divides
      (poly_exp [--a; &1]
      (@n.
           poly_divides (poly_exp [--a; &1] n) p /\
           ~poly_divides (poly_exp [--a; &1] (SUC n)) p))
      p /\
      ~poly_divides
       (poly_exp [--a; &1]
       (SUC
       (@n.
            poly_divides (poly_exp [--a; &1] n) p /\
            ~poly_divides (poly_exp [--a; &1] (SUC n)) p)))
       p [sufficient9] by (CONV_TAC SELECT_CONV THEN ASM_MESON_TAC [POLY_ORDER]), hyp2;
    qed by ONCE_ASM_REWRITE_TAC [], hyp2, sufficient9;
  end;
  poly_divides (poly_exp [--a; &1] n) p /\
  ~poly_divides (poly_exp [--a; &1] (SUC n)) p <=>
  n =
  (@n.
       poly_divides (poly_exp [--a; &1] n) p /\
       ~poly_divides (poly_exp [--a; &1] (SUC n)) p) /\
  ~(poly p = poly []) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [order], sufficient;
|miz}));;

let ORDER_THM = Miz3_inline.prove
 (`!p a. ~(poly p = poly [])
         ==> ([--a; &1] exp (order a p)) divides p /\
             ~(([--a; &1] exp (SUC(order a p))) divides p)`,
  ("@binding:Library/poly.ml:841:4:ORDER_THM:0", {miz|forall p a.
    ~(poly p = poly [])
    ==> poly_divides (poly_exp [--a; &1] (order a p)) p /\
        ~poly_divides (poly_exp [--a; &1] (SUC (order a p))) p by MESON_TAC [ORDER];
|miz}));;

let ORDER_UNIQUE = Miz3_inline.prove
 (`!p a n. ~(poly p = poly []) /\
           ([--a; &1] exp n) divides p /\
           ~(([--a; &1] exp (SUC n)) divides p)
           ==> (n = order a p)`,
  ("@binding:Library/poly.ml:847:4:ORDER_UNIQUE:0", {miz|forall p a n.
    ~(poly p = poly []) /\
    poly_divides (poly_exp [--a; &1] n) p /\
    ~poly_divides (poly_exp [--a; &1] (SUC n)) p
    ==> n = order a p by MESON_TAC [ORDER];
|miz}));;

let ORDER_POLY = Miz3_inline.prove
 (`!p q a. (poly p = poly q) ==> (order a p = order a q)`,
  ("@binding:Library/poly.ml:854:4:ORDER_POLY:0", {miz|forall p q a. poly p = poly q ==> order a p = order a q
proof
  let p q be (real)list;
  let a be real;
  assume poly p = poly q [hyp];
qed by ASM_REWRITE_TAC [order; divides; FUN_EQ_THM; POLY_MUL], hyp;
|miz}));;

let ORDER_ROOT = Miz3_inline.prove
 (`!p a. (poly p a = &0) <=> (poly p = poly []) \/ ~(order a p = 0)`,
  ("@binding:Library/poly.ml:859:4:ORDER_ROOT:0", {miz|forall p a. poly p a = &0 <=> poly p = poly [] \/ ~(order a p = 0)
proof
  let p be (real)list;
  let a be real;
  cases;
  suppose (poly p = poly []) [case_hyp];
  qed by ASM_REWRITE_TAC [poly], case_hyp;
  suppose ~(poly p = poly []) [case_hyp2];
    poly p a = &0 ==> ~(order a p = 0) [forward]
    proof
      p = [] \/ (exists q. p = [--a; &1] ** q) ==> ~(order a p = 0) [sufficient2]
      proof
        cases;
        suppose (p = []) [case_hyp3];
        qed by ASM_MESON_TAC [], case_hyp2, case_hyp3;
        suppose ~(p = []) [case_hyp4];
          now [sufficient4]
            let q be (real)list;
            assume ~(poly ([--a; &1] ** q) = poly []) [hyp];
            assume ~([--a; &1] ** q = []) [hyp2];
            thus ~(order a ([--a; &1] ** q) = 0)
            proof
              now [sufficient5]
                assume order a ([--a; &1] ** q) = 0 [hyp3];
                thus false
                proof
                  exists q'. poly ([--a; &1] ** q) = poly (([--a; &1] ** [&1]) ** q') [sufficient9]
                  proof
                    take q;
                  qed by (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; poly] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3;
                  poly_divides ([--a; &1] ** [&1]) ([--a; &1] ** q) [sufficient8] by REWRITE_TAC [divides], sufficient9;
                  ~poly_divides [&1] ([--a; &1] ** q) \/
                  poly_divides ([--a; &1] ** [&1]) ([--a; &1] ** q) [sufficient7] by DISJ2_TAC, hyp, hyp2, hyp3, sufficient8;
                  poly_divides (poly_exp [--a; &1] (order a ([--a; &1] ** q)))
                  ([--a; &1] ** q) /\
                  ~poly_divides (poly_exp [--a; &1] (SUC (order a ([--a; &1] ** q))))
                   ([--a; &1] ** q)
                  ==> false [sufficient6] by ASM_REWRITE_TAC [poly_exp; DE_MORGAN_THM], hyp, hyp2, hyp3, sufficient7;
                qed by FIRST_ASSUM
                  ((o) ((o) MP_TAC (SPEC `a:real`)) (MATCH_MP ORDER_THM)), hyp, hyp2, hyp3, sufficient6;
              end;
            qed by DISCH_TAC, hyp, hyp2, sufficient5;
          end;
          (exists q. p = [--a; &1] ** q) ==> ~(order a p = 0) [sufficient3] by DISCH_THEN (X_CHOOSE_THEN `q:real list` SUBST_ALL_TAC), case_hyp2, case_hyp4, sufficient4;
        qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, sufficient3;
      end;
    qed by DISCH_THEN ((o) MP_TAC (REWRITE_RULE [POLY_LINEAR_DIVIDES])), case_hyp2, sufficient2;
    now [backward]
      assume ~(order a p = 0) [hyp4];
      thus poly p a = &0
      proof
        ~(0 = 0)
        ==> poly_divides (poly_exp [--a; &1] 0) p /\
            ~poly_divides (poly_exp [--a; &1] (SUC 0)) p
        ==> poly p a = &0 [base] by ASM_REWRITE_TAC [poly_exp; NOT_SUC];
        now [step]
          let n be num;
          assume ~(n = 0)
          ==> poly_divides (poly_exp [--a; &1] n) p /\
              ~poly_divides (poly_exp [--a; &1] (SUC n)) p
          ==> poly p a = &0 [hyp5];
          thus ~(SUC n = 0)
          ==> poly_divides (poly_exp [--a; &1] (SUC n)) p /\
              ~poly_divides (poly_exp [--a; &1] (SUC (SUC n))) p
          ==> poly p a = &0
          proof
            now [sufficient16]
              let s be (real)list;
              thus poly (([--a; &1] ** poly_exp [--a; &1] n) ** s) a = &0 by (REWRITE_TAC [POLY_MUL; poly] THEN REAL_ARITH_TAC), case_hyp2, hyp5;
            end;
            (exists q. poly p = poly (([--a; &1] ** poly_exp [--a; &1] n) ** q))
            ==> poly p a = &0 [sufficient15] by DISCH_THEN (X_CHOOSE_THEN `s:real list` SUBST1_TAC), case_hyp2, hyp5, sufficient16;
            poly_divides ([--a; &1] ** poly_exp [--a; &1] n) p ==> poly p a = &0 [sufficient14] by REWRITE_TAC [divides], sufficient15;
            poly_divides ([--a; &1] ** poly_exp [--a; &1] n) p /\
            ~poly_divides ([--a; &1] ** [--a; &1] ** poly_exp [--a; &1] n) p
            ==> poly p a = &0 [sufficient13] by DISCH_THEN ((o) MP_TAC CONJUNCT1), case_hyp2, hyp5, sufficient14;
          qed by ASM_REWRITE_TAC [poly_exp; NOT_SUC], case_hyp2, hyp5, sufficient13;
        end;
        forall n.
            ~(n = 0)
            ==> poly_divides (poly_exp [--a; &1] n) p /\
                ~poly_divides (poly_exp [--a; &1] (SUC n)) p
            ==> poly p a = &0 [sufficient12] by INDUCT_TAC, base, step;
        ~(order a p = 0)
        ==> poly_divides (poly_exp [--a; &1] (order a p)) p /\
            ~poly_divides (poly_exp [--a; &1] (SUC (order a p))) p
        ==> poly p a = &0 [sufficient11] by SPEC_TAC (`order a p`, `n:num`), case_hyp2, sufficient12;
        poly_divides (poly_exp [--a; &1] (order a p)) p /\
        ~poly_divides (poly_exp [--a; &1] (SUC (order a p))) p
        ==> poly p a = &0 [sufficient10] by MATCH_MP_TAC, sufficient11, hyp4;
      qed by FIRST_ASSUM
        ((o) ((o) MP_TAC (SPEC `a:real`)) (MATCH_MP ORDER_THM)), case_hyp2, hyp4, sufficient10;
    end;
    poly p a = &0 <=> ~(order a p = 0) [sufficient] by EQ_TAC, forward, backward;
  qed by ASM_REWRITE_TAC [poly], case_hyp2, sufficient;
end;
|miz}));;

let ORDER_DIVIDES = Miz3_inline.prove
 (`!p a n. ([--a; &1] exp n) divides p <=>
           (poly p = poly []) \/ n <= order a p`,
  ("@binding:Library/poly.ml:880:4:ORDER_DIVIDES:0", {miz|forall p a n.
    poly_divides (poly_exp [--a; &1] n) p <=>
    poly p = poly [] \/ n <= order a p
proof
  let p be (real)list;
  let a be real;
  let n be num;
  cases;
  suppose (poly p = poly []) [case_hyp];
    exists q. poly [] = poly (poly_exp [--a; &1] n ** q) [sufficient2]
    proof
      take ([] :(real)list);
    qed by REWRITE_TAC [FUN_EQ_THM; POLY_MUL; poly; REAL_MUL_RZERO];
    poly_divides (poly_exp [--a; &1] n) p [sufficient] by ASM_REWRITE_TAC [divides], case_hyp, sufficient2;
  qed by ASM_REWRITE_TAC [], case_hyp, sufficient;
  suppose ~(poly p = poly []) [case_hyp2];
  qed by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [ORDER_THM; POLY_EXP_DIVIDES; NOT_LE; LE_SUC_LT]), case_hyp2;
end;
|miz}));;

let ORDER_DECOMP = Miz3_inline.prove
 (`!p a. ~(poly p = poly [])
         ==> ?q. (poly p = poly (([--a; &1] exp (order a p)) ** q)) /\
                 ~([--a; &1] divides q)`,
  ("@binding:Library/poly.ml:889:4:ORDER_DECOMP:0", {miz|!p a. (~(poly p = poly [])
==> (exists q.
         poly p = poly (poly_exp [--a; &1] (order a p) ** q) /\
         ~poly_divides [--a; &1] q))
proof
  let p be (real)list;
  let a be real;
  assume ~(poly p = poly []) [hyp];
  forall a.
      poly_divides (poly_exp [--a; &1] (order a p)) p /\
      ~poly_divides (poly_exp [--a; &1] (SUC (order a p))) p [fact] by MATCH_MP ORDER_THM, hyp;
  now [sufficient2]
    assume ~poly_divides (poly_exp [--a; &1] (SUC (order a p))) p [hyp2];
    thus poly_divides (poly_exp [--a; &1] (order a p)) p
    ==> (exists q.
             poly p = poly (poly_exp [--a; &1] (order a p) ** q) /\
             ~poly_divides [--a; &1] q)
    proof
      now [sufficient3]
        let q be (real)list;
        assume poly p = poly (poly_exp [--a; &1] (order a p) ** q) [hyp3];
        thus exists q.
            poly p = poly (poly_exp [--a; &1] (order a p) ** q) /\
            ~poly_divides [--a; &1] q
        proof
          now [sufficient6]
            let r be (real)list;
            assume poly q = poly ([--a; &1] ** r) [hyp4];
            thus false
            proof
              exists q. poly p = poly (poly_exp [--a; &1] (SUC (order a p)) ** q) [sufficient9]
              proof
                take r;
              qed by (ASM_REWRITE_TAC [POLY_MUL; FUN_EQ_THM; poly_exp] THEN REAL_ARITH_TAC), hyp, hyp3, hyp4;
              poly_divides (poly_exp [--a; &1] (SUC (order a p))) p [sufficient8] by REWRITE_TAC [divides], sufficient9;
              ~poly_divides (poly_exp [--a; &1] (SUC (order a p))) p ==> false [sufficient7] by ASM_REWRITE_TAC [], hyp, hyp3, hyp4, sufficient8;
            qed by MATCH_MP_TAC, sufficient7, hyp2;
          end;
          ~poly_divides [--a; &1] q [sufficient5] by DISCH_THEN
            ((o) (X_CHOOSE_TAC `r: real list`) (REWRITE_RULE [divides])), hyp, hyp2, hyp3, sufficient6;
          poly p = poly (poly_exp [--a; &1] (order a p) ** q) /\
          ~poly_divides [--a; &1] q [sufficient4] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient5;
        qed by EXISTS_TAC `q:real list`, hyp, hyp2, hyp3, sufficient4;
      end;
    qed by DISCH_THEN
      ((o) (X_CHOOSE_TAC `q:real list`) (REWRITE_RULE [divides])), hyp, hyp2, sufficient3;
  end;
  (forall a.
       poly_divides (poly_exp [--a; &1] (order a p)) p /\
       ~poly_divides (poly_exp [--a; &1] (SUC (order a p))) p)
  ==> (exists q.
           poly p = poly (poly_exp [--a; &1] (order a p) ** q) /\
           ~poly_divides [--a; &1] q) [sufficient] by DISCH_THEN
    ((o) (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) (SPEC `a:real`)), hyp, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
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
  ("@binding:Library/poly.ml:950:4:ORDER_DIFF:0", {miz|forall p a.
    ~(poly (poly_diff p) = poly []) /\ ~(order a p = 0)
    ==> order a p = SUC (order a (poly_diff p))
proof
  let p be (real)list;
  let a be real;
  now [sufficient]
    assume ~(poly (poly_diff p) = poly []) [hyp];
    thus ~(order a p = 0) ==> order a p = SUC (order a (poly_diff p))
    proof
      ~(poly p = poly []) [first] by ASM_MESON_TAC [POLY_DIFF_ZERO], hyp;
      ~(poly p = poly [])
      ==> ~(order a p = 0)
      ==> order a p = SUC (order a (poly_diff p)) [second]
      proof
        now [sufficient2]
          let q be (real)list;
          thus poly p = poly (poly_exp [--a; &1] (order a p) ** q) /\
          ~poly_divides [--a; &1] q
          ==> ~(order a p = 0)
          ==> order a p = SUC (order a (poly_diff p))
          proof
            poly p = poly (poly_exp [--a; &1] 0 ** q) /\ ~poly_divides [--a; &1] q
            ==> ~(0 = 0)
            ==> 0 = SUC (order a (poly_diff p)) [base] by REWRITE_TAC [NOT_SUC; SUC_INJ];
            now [step]
              let n be num;
              assume poly p = poly (poly_exp [--a; &1] n ** q) /\ ~poly_divides [--a; &1] q
              ==> ~(n = 0)
              ==> n = SUC (order a (poly_diff p)) [hyp2];
              thus poly p = poly (poly_exp [--a; &1] (SUC n) ** q) /\
              ~poly_divides [--a; &1] q
              ==> ~(SUC n = 0)
              ==> SUC n = SUC (order a (poly_diff p))
              proof
                poly p = poly (poly_exp [--a; &1] (SUC n) ** q) /\
                ~poly_divides [--a; &1] q
                ==> n = order a (poly_diff p) [sufficient4]
                proof
                  assume poly p = poly (poly_exp [--a; &1] (SUC n) ** q) /\
                  ~poly_divides [--a; &1] q [hyp3];
                  poly p = poly (poly_exp [--a; &1] (SUC n) ** q) [part] by MESON_TAC, hyp3;
                  ~poly_divides [--a; &1] q [part2] by MESON_TAC, hyp3;
                  forall r.
                      poly_divides r (poly_diff p) <=>
                      poly_divides r (poly_diff (poly_exp [--a; &1] (SUC n) ** q)) [first2]
                  proof
                    let r be (real)list;
                  qed by (REWRITE_TAC [divides] THEN FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP POLY_DIFF_WELLDEF th])), hyp, hyp2, part, part2;
                  poly_divides (poly_exp [--a; &1] n)
                  (poly_diff (poly_exp [--a; &1] (SUC n) ** q)) /\
                  ~poly_divides (poly_exp [--a; &1] (SUC n))
                   (poly_diff (poly_exp [--a; &1] (SUC n) ** q)) [second2]
                  proof
                    thus poly_divides (poly_exp [--a; &1] n)
                    (poly_diff (poly_exp [--a; &1] (SUC n) ** q))
                    proof
                      exists q'.
                          forall x.
                              poly (poly_diff (poly_exp [--a; &1] (SUC n) ** q)) x =
                              poly (poly_exp [--a; &1] n ** q') x [sufficient24]
                      proof
                        take [--a; &1] ** poly_diff q ++ &(SUC n) ## q;
                        forall x.
                            poly (poly_exp [--a; &1] (SUC n)) x * poly (poly_diff q) x +
                            (&(SUC n) * poly (poly_exp [--a; &1] n) x) * poly q x =
                            poly (poly_exp [--a; &1] n) x *
                            (poly [--a; &1] x * poly (poly_diff q) x + &(SUC n) * poly q x) [sufficient25] by (REWRITE_TAC [poly_exp; POLY_MUL] THEN REAL_ARITH_TAC), hyp, hyp2, part, part2;
                      qed by REWRITE_TAC
                        [POLY_DIFF_MUL; POLY_DIFF_EXP_PRIME; POLY_ADD; POLY_MUL; POLY_CMUL], sufficient25;
                    qed by REWRITE_TAC [divides; FUN_EQ_THM], sufficient24;
                    thus ~poly_divides (poly_exp [--a; &1] (SUC n))
                     (poly_diff (poly_exp [--a; &1] (SUC n) ** q))
                    proof
                      now [sufficient8]
                        let r be (real)list;
                        assume forall x.
                            poly (poly_exp [--a; &1] (SUC n)) x * poly (poly_diff q) x +
                            (&(SUC n) * poly (poly_exp [--a; &1] n) x) * poly q x =
                            poly (poly_exp [--a; &1] (SUC n)) x * poly r x [hyp4];
                        thus false
                        proof
                          exists q'. poly q = poly ([--a; &1] ** q') [sufficient10]
                          proof
                            take inv (&(SUC n)) ## (r ++ neg (poly_diff q));
                            poly (poly_exp [--a; &1] n ** q) =
                            poly
                            (poly_exp [--a; &1] n **
                             [--a; &1] **
                             (inv (&(SUC n)) ## (r ++ neg (poly_diff q)))) [first3]
                            proof
                              forall x.
                                  poly (poly_exp [--a; &1] n ** q) x =
                                  poly
                                  (poly_exp [--a; &1] n **
                                   [--a; &1] **
                                   (inv (&(SUC n)) ## (r ++ neg (poly_diff q))))
                                  x [sufficient11]
                              proof
                                let x be real;
                                forall a b. &(SUC n) * a = &(SUC n) * b ==> a = b [first4] by REWRITE_TAC [REAL_EQ_MUL_LCANCEL; REAL_OF_NUM_EQ; NOT_SUC];
                                &(SUC n) * poly (poly_exp [--a; &1] n ** q) x =
                                &(SUC n) *
                                poly
                                (poly_exp [--a; &1] n **
                                 [--a; &1] **
                                 (inv (&(SUC n)) ## (r ++ neg (poly_diff q))))
                                x [second3]
                                proof
                                  forall a b c. &(SUC n) * a * b * inv (&(SUC n)) * c = a * b * c [first5]
                                  proof
                                    now [sufficient13]
                                      let a' b c be real;
                                      thus &(SUC n) * a' * b * inv (&(SUC n)) * c = a' * b * c
                                      proof
                                        ~(&(SUC n) = &0) [sufficient22] by REWRITE_TAC [REAL_OF_NUM_EQ; NOT_SUC];
                                        &(SUC n) * inv (&(SUC n)) = &1 [sufficient21] by MATCH_MP_TAC REAL_MUL_RINV, sufficient22;
                                        c * &(SUC n) * inv (&(SUC n)) = c * &1 [sufficient20] by AP_TERM_TAC, sufficient21;
                                        (c * &(SUC n)) * inv (&(SUC n)) = c * &1 [sufficient19] by REWRITE_TAC [GSYM REAL_MUL_ASSOC], sufficient20;
                                        (c * &(SUC n)) * inv (&(SUC n)) = c [sufficient18] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID], hyp, hyp2, part, hyp4, sufficient19;
                                        inv (&(SUC n)) * c * &(SUC n) = c [sufficient17] by GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM], hyp, hyp2, part, hyp4, sufficient18;
                                        b * inv (&(SUC n)) * c * &(SUC n) = b * c [sufficient16] by AP_TERM_TAC, sufficient17;
                                        a' * b * inv (&(SUC n)) * c * &(SUC n) = a' * b * c [sufficient15] by AP_TERM_TAC, sufficient16;
                                        (a' * b * inv (&(SUC n)) * c) * &(SUC n) = a' * b * c [sufficient14] by REWRITE_TAC [GSYM REAL_MUL_ASSOC], sufficient15;
                                      qed by GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM], hyp, hyp2, part, hyp4, sufficient14;
                                    end;
                                  qed by REPEAT GEN_TAC, hyp, hyp2, part, hyp4, sufficient13;
                                  &(SUC n) * poly (poly_exp [--a; &1] n) x * poly q x =
                                  poly (poly_exp [--a; &1] n) x *
                                  poly [--a; &1] x *
                                  poly (r ++ neg (poly_diff q)) x [second4]
                                  proof
                                    poly (poly_exp [--a; &1] (SUC n)) x * poly (poly_diff q) x +
                                    (&(SUC n) * poly (poly_exp [--a; &1] n) x) * poly q x =
                                    poly (poly_exp [--a; &1] (SUC n)) x * poly r x [fact] by SPEC `x:real`, hyp4;
                                    poly (poly_exp [--a; &1] (SUC n)) x * poly (poly_diff q) x +
                                    (&(SUC n) * poly (poly_exp [--a; &1] n) x) * poly q x =
                                    poly (poly_exp [--a; &1] (SUC n)) x * poly r x
                                    ==> &(SUC n) * poly (poly_exp [--a; &1] n) x * poly q x =
                                        poly (poly_exp [--a; &1] n) x *
                                        poly [--a; &1] x *
                                        poly (r ++ neg (poly_diff q)) x [sufficient23] by (REWRITE_TAC [poly_exp; POLY_MUL; POLY_ADD; POLY_NEG] THEN REAL_ARITH_TAC), hyp, hyp2, part, hyp4;
                                  qed by MATCH_MP_TAC, sufficient23, fact;
                                  &(SUC n) * poly (poly_exp [--a; &1] n) x * poly q x =
                                  &(SUC n) *
                                  poly (poly_exp [--a; &1] n) x *
                                  poly [--a; &1] x *
                                  inv (&(SUC n)) *
                                  poly (r ++ neg (poly_diff q)) x [sufficient12] by SUBGOAL_THEN
                                    `!a b c. &(SUC n) * a * b * inv(&(SUC n)) * c =
                                                            a * b * c`
                                    (fun th -> REWRITE_TAC [th]), hyp, hyp2, part, hyp4, first5, second4;
                                qed by REWRITE_TAC [POLY_MUL; POLY_CMUL], sufficient12;
                              qed by SUBGOAL_THEN `!a b. (&(SUC n) * a = &(SUC n) * b) ==> (a = b)`
                                MATCH_MP_TAC, hyp, hyp2, part, hyp4, first4, second3;
                            qed by REWRITE_TAC [FUN_EQ_THM], sufficient11;
                            poly (poly_exp [--a; &1] n ** q) =
                            poly
                            (poly_exp [--a; &1] n **
                             [--a; &1] **
                             (inv (&(SUC n)) ## (r ++ neg (poly_diff q))))
                            ==> poly q =
                                poly ([--a; &1] ** (inv (&(SUC n)) ## (r ++ neg (poly_diff q)))) [second5] by MESON_TAC [POLY_MUL_LCANCEL; POLY_EXP_PRIME_EQ_0], hyp, hyp2, part, hyp4;
                          qed by SUBGOAL_THEN
                            `(poly:(real)list->real->real)
                          ((poly_mul:(real)list->(real)list->(real)list)
                           ((poly_exp:(real)list->num->(real)list)
                            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
                           (n:num))
                          (q:(real)list)) =
                          (poly:(real)list->real->real)
                          ((poly_mul:(real)list->(real)list->(real)list)
                           ((poly_exp:(real)list->num->(real)list)
                            [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
                           (n:num))
                          ((poly_mul:(real)list->(real)list->(real)list)
                           [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
                          ((poly_cmul:real->(real)list->(real)list)
                           ((real_inv:real->real) ((real_of_num:num->real)((SUC:num->num) (n:num))))
                          ((poly_add:(real)list->(real)list->(real)list) (r:(real)list)
                          ((poly_neg:(real)list->(real)list)
                          ((poly_diff:(real)list->(real)list) (q:(real)list)))))))`
                            MP_TAC, hyp, hyp2, part, hyp4, first3, second5;
                          ~poly_divides [--a; &1] q ==> false [sufficient9] by REWRITE_TAC [divides], sufficient10;
                        qed by MATCH_MP_TAC, sufficient9, part2;
                      end;
                      ~(exists q'.
                            forall x.
                                poly (poly_exp [--a; &1] (SUC n)) x * poly (poly_diff q) x +
                                (&(SUC n) * poly (poly_exp [--a; &1] n) x) * poly q x =
                                poly (poly_exp [--a; &1] (SUC n)) x * poly q' x) [sufficient7] by DISCH_THEN (X_CHOOSE_THEN `r:real list` ASSUME_TAC), hyp, hyp2, part, part2, sufficient8;
                    qed by REWRITE_TAC
                      [FUN_EQ_THM;
                      divides;
                      POLY_DIFF_MUL;
                      POLY_DIFF_EXP_PRIME;
                      POLY_ADD;
                      POLY_MUL;
                      POLY_CMUL], sufficient7;
                  end;
                  poly_divides (poly_exp [--a; &1] n) (poly_diff p) /\
                  ~poly_divides (poly_exp [--a; &1] (SUC n)) (poly_diff p) [sufficient6] by SUBGOAL_THEN
                    `!(r:(real)list).
                      (poly_divides:(real)list->(real)list->bool) (r:(real)list)
                      ((poly_diff:(real)list->(real)list) (p:(real)list)) =
                      (poly_divides:(real)list->(real)list->bool) (r:(real)list)
                      ((poly_diff:(real)list->(real)list)
                      ((poly_mul:(real)list->(real)list->(real)list)
                       ((poly_exp:(real)list->num->(real)list)
                        [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
                       ((SUC:num->num) (n:num)))
                      (q:(real)list)))`
                    (fun th -> REWRITE_TAC [th]), hyp, hyp2, part, part2, first2, second2;
                  ~(poly (poly_diff p) = poly []) /\
                  poly_divides (poly_exp [--a; &1] n) (poly_diff p) /\
                  ~poly_divides (poly_exp [--a; &1] (SUC n)) (poly_diff p) [sufficient5] by ASM_REWRITE_TAC [], hyp, hyp2, part, part2, sufficient6;
                qed by MATCH_MP_TAC ORDER_UNIQUE, sufficient5;
              qed by REWRITE_TAC [NOT_SUC; SUC_INJ], sufficient4;
            end;
            forall n.
                poly p = poly (poly_exp [--a; &1] n ** q) /\
                ~poly_divides [--a; &1] q
                ==> ~(n = 0)
                ==> n = SUC (order a (poly_diff p)) [sufficient3] by INDUCT_TAC, base, step;
          qed by SPEC_TAC (`order a p`, `n:num`), hyp, sufficient3;
        end;
      qed by DISCH_THEN
        ((o)
           ((o) (X_CHOOSE_THEN `q:real list` MP_TAC)
              (SPEC `a:real`)) (MATCH_MP ORDER_DECOMP)), hyp, sufficient2;
    qed by SUBGOAL_THEN `~(poly p = poly [])` MP_TAC, hyp, first, second;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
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
  ("@binding:Library/poly.ml:1014:4:POLY_SQUAREFREE_DECOMP_ORDER:0", {miz|forall p q d e r s.
    ~(poly (poly_diff p) = poly []) /\
    poly p = poly (q ** d) /\
    poly (poly_diff p) = poly (e ** d) /\
    poly d = poly (r ** p ++ s ** poly_diff p)
    ==> (forall a. order a q = (if order a p = 0 then 0 else 1))
proof
  let p q d e r s be (real)list;
  assume ~(poly (poly_diff p) = poly []) /\
  poly p = poly (q ** d) /\
  poly (poly_diff p) = poly (e ** d) /\
  poly d = poly (r ** p ++ s ** poly_diff p) [hyp];
  ~(poly (poly_diff p) = poly []) [part] by MESON_TAC, hyp;
  poly p = poly (q ** d) [part2] by MESON_TAC, hyp;
  poly (poly_diff p) = poly (e ** d) [part3] by MESON_TAC, hyp;
  poly d = poly (r ** p ++ s ** poly_diff p) [part4] by MESON_TAC, hyp;
  let a be real;
  order a p = order a q + order a d [first]
  proof
    exists y. order a p = y /\ y = order a q + order a d [sufficient]
    proof
      take order a (q ** d);
      thus order a p = order a (q ** d) by MATCH_MP_TAC ORDER_POLY, part2;
      thus order a (q ** d) = order a q + order a d
      proof
        ~(poly (q ** d) = poly []) [sufficient2] by (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV) [SYM th]) THEN ASM_MESON_TAC [POLY_DIFF_ZERO]), part, part2, part3, part4;
      qed by MATCH_MP_TAC ORDER_MUL, sufficient2;
    end;
  qed by MATCH_MP_TAC EQ_TRANS, sufficient;
  order a p = order a q + order a d
  ==> order a q = (if order a p = 0 then 0 else 1) [second]
  proof
    cases;
    suppose order a p = 0 [case_hyp];
    qed by (ASM_REWRITE_TAC [] THEN ARITH_TAC), part, part2, part3, part4, case_hyp;
    suppose ~(order a p = 0) [case_hyp2];
      order a (poly_diff p) = order a e + order a d [first2]
      proof
        exists y. order a (poly_diff p) = y /\ y = order a e + order a d [sufficient4]
        proof
          take order a (e ** d);
          thus order a (poly_diff p) = order a (e ** d) by ASM_MESON_TAC [ORDER_POLY], part, part2, part3, part4, case_hyp2;
          thus order a (e ** d) = order a e + order a d by ASM_MESON_TAC [ORDER_MUL], part, part2, part3, part4, case_hyp2;
        end;
      qed by MATCH_MP_TAC EQ_TRANS, sufficient4;
      order a (poly_diff p) = order a e + order a d
      ==> order a p = order a q + order a d
      ==> order a q = 1 [second2]
      proof
        ~(poly p = poly []) [fact] by ASM_MESON_TAC [POLY_DIFF_ZERO], part, part2, part3, part4, case_hyp2;
        now [sufficient9]
          assume order a (poly_diff p) = PRE (order a p) [hyp2];
          thus order a p = SUC (order a (poly_diff p))
          ==> order a (poly_diff p) = order a e + order a d
          ==> order a p = order a q + order a d
          ==> order a q = 1
          proof
            order a (poly_diff p) <= order a d [first3]
            proof
              poly_divides (poly_exp [--a; &1] (order a (poly_diff p))) d [first4]
              proof
                poly_divides (poly_exp [--a; &1] (order a (poly_diff p))) p /\
                poly_divides (poly_exp [--a; &1] (order a (poly_diff p))) (poly_diff p) [first5]
                proof
                  PRE (order a p) <= order a p [sufficient12] by ARITH_TAC, part, part2, part3, part4, case_hyp2, fact, hyp2;
                  order a (poly_diff p) <= order a p [sufficient11] by REWRITE_TAC
                    [ASSUME
                       `(order:real->(real)list->num) (a:real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list)) =
                  (PRE:num->num) ((order:real->(real)list->num) (a:real) (p:(real)list))`], sufficient12;
                  poly p = poly [] \/ order a (poly_diff p) <= order a p [sufficient10] by DISJ2_TAC, part, part2, part3, part4, case_hyp2, fact, hyp2, sufficient11;
                qed by REWRITE_TAC [ORDER_DIVIDES; LE_REFL], sufficient10;
                poly_divides (poly_exp [--a; &1] (order a (poly_diff p))) p /\
                poly_divides (poly_exp [--a; &1] (order a (poly_diff p))) (poly_diff p)
                ==> poly_divides (poly_exp [--a; &1] (order a (poly_diff p))) d [second3]
                proof
                  (exists q.
                       poly (poly_diff p) =
                       poly (poly_exp [--a; &1] (order a (poly_diff p)) ** q))
                  ==> (exists q.
                           poly p =
                           poly (poly_exp [--a; &1] (order a (poly_diff p)) ** q))
                  ==> (exists q.
                           poly (r ** p ++ s ** poly_diff p) =
                           poly (poly_exp [--a; &1] (order a (poly_diff p)) ** q)) [sufficient16]
                  proof
                    assume exists q.
                        poly (poly_diff p) =
                        poly (poly_exp [--a; &1] (order a (poly_diff p)) ** q) [given2];
                    consider f such that poly (poly_diff p) =
                    poly (poly_exp [--a; &1] (order a (poly_diff p)) ** f) [given_fact] by MESON_TAC, given2;
                    assume exists q.
                        poly p = poly (poly_exp [--a; &1] (order a (poly_diff p)) ** q) [given3];
                    consider g such that poly p = poly (poly_exp [--a; &1] (order a (poly_diff p)) ** g) [given_fact2] by MESON_TAC, given3;
                    take r ** g ++ s ** f;
                  qed by (ASM_REWRITE_TAC [FUN_EQ_THM; POLY_MUL; POLY_ADD] THEN ARITH_TAC), given_fact, given_fact2;
                  (exists q.
                       poly (poly_diff p) =
                       poly (poly_exp [--a; &1] (order a (poly_diff p)) ** q))
                  ==> (exists q.
                           poly p =
                           poly (poly_exp [--a; &1] (order a (poly_diff p)) ** q))
                  ==> (exists q.
                           poly (r ** p ++ s ** poly_diff p) =
                           poly (poly_exp [--a; &1] (order a (poly_diff p)) ** q)) [sufficient15] by POP_ASSUM_LIST (K ALL_TAC), part, part2, part3, part4, case_hyp2, fact, hyp2, sufficient16;
                  (exists q.
                       poly (poly_diff p) =
                       poly (poly_exp [--a; &1] (order a (poly_diff p)) ** q))
                  ==> (exists q.
                           poly p =
                           poly (poly_exp [--a; &1] (order a (poly_diff p)) ** q))
                  ==> (exists q.
                           poly d =
                           poly (poly_exp [--a; &1] (order a (poly_diff p)) ** q)) [sufficient14] by REWRITE_TAC
                    [ASSUME
                       `(poly:(real)list->real->real) (d:(real)list) =
                  (poly:(real)list->real->real)
                  ((poly_add:(real)list->(real)list->(real)list)
                   ((poly_mul:(real)list->(real)list->(real)list) (r:(real)list)
                   (p:(real)list))
                  ((poly_mul:(real)list->(real)list->(real)list) (s:(real)list)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))))`], sufficient15;
                  poly_divides (poly_exp [--a; &1] (order a (poly_diff p))) (poly_diff p)
                  ==> poly_divides (poly_exp [--a; &1] (order a (poly_diff p))) p
                  ==> poly_divides (poly_exp [--a; &1] (order a (poly_diff p))) d [sufficient13] by REWRITE_TAC [divides], sufficient14;
                qed by DISCH_THEN (CONJUNCTS_THEN MP_TAC), part, part2, part3, part4, case_hyp2, fact, hyp2, sufficient13;
              qed by SUBGOAL_THEN
                `(poly_divides:(real)list->(real)list->bool)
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
              ((poly_diff:(real)list->(real)list) (p:(real)list))`
                MP_TAC, part, part2, part3, part4, case_hyp2, fact, hyp2, first5, second3;
              poly_divides (poly_exp [--a; &1] (order a (poly_diff p))) d
              ==> order a (poly_diff p) <= order a d [second4] by ASM_MESON_TAC [POLY_ENTIRE; ORDER_DIVIDES], part, part2, part3, part4, case_hyp2, fact, hyp2;
            qed by SUBGOAL_THEN
              `(poly_divides:(real)list->(real)list->bool)
            ((poly_exp:(real)list->num->(real)list)
             [(real_neg:real->real) (a:real); (real_of_num:num->real)1]
            ((order:real->(real)list->num) (a:real)
            ((poly_diff:(real)list->(real)list) (p:(real)list))))
            (d:(real)list)`
              MP_TAC, part, part2, part3, part4, case_hyp2, fact, hyp2, first4, second4;
            order a (poly_diff p) <= order a d
            ==> order a p = SUC (order a (poly_diff p))
            ==> order a (poly_diff p) = order a e + order a d
            ==> order a p = order a q + order a d
            ==> order a q = 1 [second5] by ARITH_TAC, part, part2, part3, part4, case_hyp2, fact, hyp2;
          qed by SUBGOAL_THEN
            `(order:real->(real)list->num) (a:real)
          ((poly_diff:(real)list->(real)list) (p:(real)list)) <=
          (order:real->(real)list->num) (a:real) (d:(real)list)`
            MP_TAC, part, part2, part3, part4, case_hyp2, fact, hyp2, first3, second5;
        end;
        PRE (order a p) = order a (poly_diff p)
        ==> order a p = SUC (order a (poly_diff p))
        ==> order a (poly_diff p) = order a e + order a d
        ==> order a p = order a q + order a d
        ==> order a q = 1 [sufficient8] by DISCH_THEN ((o) ASSUME_TAC SYM), part, part2, part3, part4, case_hyp2, fact, sufficient9;
        PRE (order a p) = PRE (SUC (order a (poly_diff p)))
        ==> order a p = SUC (order a (poly_diff p))
        ==> order a (poly_diff p) = order a e + order a d
        ==> order a p = order a q + order a d
        ==> order a q = 1 [sufficient7] by REWRITE_TAC [PRE], sufficient8;
        order a p = SUC (order a (poly_diff p))
        ==> order a (poly_diff p) = order a e + order a d
        ==> order a p = order a q + order a d
        ==> order a q = 1 [sufficient6] by DISCH_THEN
          (fun th -> then_ (MP_TAC th) (MP_TAC (AP_TERM `PRE` th))), part, part2, part3, part4, case_hyp2, fact, sufficient7;
        (~(poly (poly_diff p) = poly []) /\ ~(order a p = 0)
         ==> order a p = SUC (order a (poly_diff p)))
        ==> order a (poly_diff p) = order a e + order a d
        ==> order a p = order a q + order a d
        ==> order a q = 1 [sufficient5] by ASM_REWRITE_TAC [], part, part2, part3, part4, case_hyp2, fact, sufficient6;
      qed by MP_TAC (SPECL [`p:real list`; `a:real`] ORDER_DIFF), part, part2, part3, part4, case_hyp2, fact, sufficient5;
      order a p = order a q + order a d ==> order a q = 1 [sufficient3] by SUBGOAL_THEN
        `(order:real->(real)list->num) (a:real)
      ((poly_diff:(real)list->(real)list) (p:(real)list)) =
      (order:real->(real)list->num) (a:real) (e:(real)list) +
      (order:real->(real)list->num) (a:real) (d:(real)list)`
        MP_TAC, part, part2, part3, part4, case_hyp2, first2, second2;
    qed by ASM_REWRITE_TAC [], part, part2, part3, part4, case_hyp2, sufficient3;
  end;
qed by SUBGOAL_THEN `order a p = order a q + order a d` MP_TAC, part, part2, part3, part4, first, second;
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
  ("@binding:Library/poly.ml:1074:4:RSQUAREFREE_ROOTS:0", {miz|forall p.
    rsquarefree p <=>
    (forall a. ~(poly p a = &0 /\ poly (poly_diff p) a = &0))
proof
  let p be (real)list;
  ~(poly p = poly []) /\ (forall a. order a p = 0 \/ order a p = 1) <=>
  (forall a. ~(poly p a = &0 /\ poly (poly_diff p) a = &0)) [sufficient]
  proof
    cases;
    suppose (poly p = poly []) [case_hyp];
      ~(forall a. ~(poly [] a = &0 /\ poly (poly_diff p) a = &0)) [sufficient2] by (FIRST_ASSUM ((o) SUBST1_TAC (MATCH_MP POLY_DIFF_ZERO)) THEN ASM_REWRITE_TAC [poly; NOT_FORALL_THM]), case_hyp;
    qed by ASM_REWRITE_TAC [], case_hyp, sufficient2;
    suppose ~(poly p = poly []) [case_hyp2];
      (forall a. order a p = 0 \/ order a p = 1) <=>
      (forall a. ~(poly p a = &0 /\ poly (poly_diff p) a = &0)) [sufficient3]
      proof
        cases;
        suppose (poly (poly_diff p) = poly []) [case_hyp3];
          now [sufficient5]
            let h be real;
            thus poly p = poly [h]
            ==> ((forall a. order a p = 0 \/ order a p = 1) <=>
                 (forall a. ~(poly p a = &0 /\ poly [] a = &0)))
            proof
              now [sufficient6]
                assume (poly p = poly [h]) [hyp];
                thus poly p = poly [h]
                ==> ((forall a. order a p = 0 \/ order a p = 1) <=>
                     (forall a. ~(poly p a = &0 /\ poly [] a = &0)))
                proof
                  ~(h = &0)
                  ==> ((forall a. order a [h] = 0 \/ order a [h] = 1) <=> ~(h = &0)) [sufficient10]
                  proof
                    assume ~(h = &0) [hyp2];
                    forall a. order a [h] = 0 \/ order a [h] = 1 [sufficient11]
                    proof
                      let a be real;
                      (poly [h] a = &0 <=> poly [h] = poly [] \/ ~(order a [h] = 0))
                      ==> order a [h] = 0 [sufficient13] by ASM_REWRITE_TAC [FUN_EQ_THM; poly; REAL_MUL_RZERO; REAL_ADD_RID], hyp2;
                      order a [h] = 0 [sufficient12] by MP_TAC (SPECL [`[h:real]`; `a:real`] ORDER_ROOT), case_hyp3, hyp, hyp2, sufficient13;
                    qed by DISJ1_TAC, case_hyp3, hyp, hyp2, sufficient12;
                  qed by ASM_REWRITE_TAC [], case_hyp3, hyp, hyp2, sufficient11;
                  ~(poly [h] = poly [])
                  ==> ((forall a. order a [h] = 0 \/ order a [h] = 1) <=>
                       (forall a. ~(h + a * &0 = &0))) [sufficient9] by REWRITE_TAC [FUN_EQ_THM; poly; REAL_MUL_RZERO; REAL_ADD_RID], sufficient10;
                  ~(poly p = poly [])
                  ==> ((forall a. order a [h] = 0 \/ order a [h] = 1) <=>
                       (forall a. ~(poly p a = &0 /\ poly [] a = &0))) [sufficient8] by ASM_REWRITE_TAC [poly], case_hyp3, hyp, sufficient9;
                  (forall a. order a [h] = 0 \/ order a [h] = 1) <=>
                  (forall a. ~(poly p a = &0 /\ poly [] a = &0)) [sufficient7] by MATCH_MP_TAC, sufficient8, case_hyp2;
                qed by DISCH_THEN (fun th -> REWRITE_TAC [MATCH_MP ORDER_POLY th]), case_hyp2, case_hyp3, hyp, sufficient7;
              end;
            qed by DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (MP_TAC th)), case_hyp2, case_hyp3, sufficient6;
          end;
          (forall a. order a p = 0 \/ order a p = 1) <=>
          (forall a. ~(poly p a = &0 /\ poly [] a = &0)) [sufficient4] by FIRST_ASSUM
            ((o) (X_CHOOSE_THEN `h:real` MP_TAC)
               (MATCH_MP POLY_DIFF_ISZERO)), case_hyp2, case_hyp3, sufficient5;
        qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp3, sufficient4;
        suppose ~(poly (poly_diff p) = poly []) [case_hyp4];
        qed by (ASM_REWRITE_TAC [ORDER_ROOT; DE_MORGAN_THM; num_CONV `1`] THEN ASM_MESON_TAC [ORDER_DIFF; SUC_INJ]), case_hyp2, case_hyp4;
      end;
    qed by ASM_REWRITE_TAC [], case_hyp2, sufficient3;
  end;
qed by REWRITE_TAC [rsquarefree], sufficient;
|miz}));;

let RSQUAREFREE_DECOMP = Miz3_inline.prove
 (`!p a. rsquarefree p /\ (poly p a = &0)
         ==> ?q. (poly p = poly ([--a; &1] ** q)) /\
                 ~(poly q a = &0)`,
  ("@binding:Library/poly.ml:1094:4:RSQUAREFREE_DECOMP:0", {miz|forall p a.
    rsquarefree p /\ poly p a = &0
    ==> (exists q. poly p = poly ([--a; &1] ** q) /\ ~(poly q a = &0))
proof
  let p be (real)list;
  let a be real;
  (~(poly p = poly []) /\ (forall a. order a p = 0 \/ order a p = 1)) /\
  poly p a = &0
  ==> (exists q. poly p = poly ([--a; &1] ** q) /\ ~(poly q a = &0)) [sufficient]
  proof
    assume (~(poly p = poly []) /\ (forall a. order a p = 0 \/ order a p = 1)) /\
    poly p a = &0 [hyp];
    ~(poly p = poly []) [part] by MESON_TAC, hyp;
    forall a. order a p = 0 \/ order a p = 1 [part2] by MESON_TAC, hyp;
    poly p a = &0 [part3] by MESON_TAC, hyp;
    forall a.
        exists q.
            poly p = poly (poly_exp [--a; &1] (order a p) ** q) /\
            ~poly_divides [--a; &1] q [fact] by MATCH_MP ORDER_DECOMP, part;
    now [sufficient3]
      let q be (real)list;
      thus poly p = poly (poly_exp [--a; &1] (order a p) ** q) /\
      ~poly_divides [--a; &1] q
      ==> (exists q. poly p = poly ([--a; &1] ** q) /\ ~(poly q a = &0))
      proof
        now [first]
          assume order a p = 0 [hyp2];
          thus poly p = poly [] \/ ~(order a p = 0)
          ==> poly p = poly (poly_exp [--a; &1] (order a p) ** q) /\
              ~poly_divides [--a; &1] q
          ==> (exists q. poly p = poly ([--a; &1] ** q) /\ ~(poly q a = &0)) by ASM_REWRITE_TAC [], part, hyp2;
        end;
        now [second]
          assume order a p = 1 [hyp3];
          thus poly p = poly [] \/ ~(order a p = 0)
          ==> poly p = poly (poly_exp [--a; &1] (order a p) ** q) /\
              ~poly_divides [--a; &1] q
          ==> (exists q. poly p = poly ([--a; &1] ** q) /\ ~(poly q a = &0))
          proof
            now [sufficient7]
              assume ~(poly (poly_exp [--a; &1] 1 ** q) = poly []) [hyp4];
              assume poly (poly_exp [--a; &1] 1 ** q) a = &0 [hyp5];
              assume ~poly_divides [--a; &1] q [hyp6];
              thus exists q'.
                  poly (poly_exp [--a; &1] 1 ** q) = poly ([--a; &1] ** q') /\
                  ~(poly q' a = &0)
              proof
                take q;
                thus poly (poly_exp [--a; &1] 1 ** q) = poly ([--a; &1] ** q)
                proof
                  forall x.
                      poly (poly_exp [--a; &1] 1) x * poly q x =
                      poly [--a; &1] x * poly q x [sufficient14]
                  proof
                    let x be real;
                    poly [--a; &1] x * poly [&1] x = poly [--a; &1] x [sufficient18] by (REWRITE_TAC [poly] THEN REAL_ARITH_TAC), hyp4, part2, hyp5, hyp3, hyp6;
                    poly (poly_exp [--a; &1] (SUC 0)) x = poly [--a; &1] x [sufficient17] by REWRITE_TAC [poly_exp; POLY_MUL], sufficient18;
                    poly (poly_exp [--a; &1] 1) x = poly [--a; &1] x [sufficient16] by GEN_REWRITE_TAC ((o) ((o) LAND_CONV LAND_CONV) RAND_CONV)
                      [num_CONV `1`], hyp4, part2, hyp5, hyp3, hyp6, sufficient17;
                    (*) (poly (poly_exp [--a; &1] 1) x) = (*) (poly [--a; &1] x) [sufficient15] by AP_TERM_TAC, sufficient16;
                  qed by AP_THM_TAC, hyp4, part2, hyp5, hyp3, hyp6, sufficient15;
                qed by REWRITE_TAC [FUN_EQ_THM; POLY_MUL], sufficient14;
                thus ~(poly q a = &0)
                proof
                  now [sufficient8]
                    assume poly q a = &0 [hyp7];
                    thus false
                    proof
                      q = [] \/ (exists q'. q = [--a; &1] ** q')
                      ==> (exists q'. poly q = poly ([--a; &1] ** q')) [sufficient12]
                      proof
                        cases;
                        suppose (q = []) [case_hyp];
                          exists q'. poly [] = poly ([--a; &1] ** q') [sufficient13]
                          proof
                            take ([] :(real)list);
                          qed by REWRITE_TAC [FUN_EQ_THM; POLY_MUL; poly; REAL_MUL_RZERO];
                        qed by ASM_REWRITE_TAC [], hyp4, part2, hyp5, hyp3, case_hyp, sufficient13;
                        suppose ~(q = []) [case_hyp2];
                        qed by (ASM_REWRITE_TAC [] THEN MESON_TAC []), hyp4, part2, hyp5, hyp3, case_hyp2;
                      end;
                      poly q a = &0 ==> (exists q'. poly q = poly ([--a; &1] ** q')) [sufficient11] by GEN_REWRITE_TAC LAND_CONV [POLY_LINEAR_DIVIDES], hyp4, part2, hyp5, hyp3, sufficient12;
                      exists q'. poly q = poly ([--a; &1] ** q') [sufficient10] by MATCH_MP_TAC, sufficient11, hyp7;
                      ~poly_divides [--a; &1] q ==> false [sufficient9] by REWRITE_TAC [divides], sufficient10;
                    qed by MATCH_MP_TAC, sufficient9, hyp6;
                  end;
                qed by DISCH_TAC, hyp4, part2, hyp5, hyp3, hyp6, sufficient8;
              end;
            end;
            poly p = poly (poly_exp [--a; &1] 1 ** q) /\ ~poly_divides [--a; &1] q
            ==> (exists q. poly p = poly ([--a; &1] ** q) /\ ~(poly q a = &0)) [sufficient6] by DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC), part, part2, part3, hyp3, sufficient7;
            ~(1 = 0)
            ==> poly p = poly (poly_exp [--a; &1] 1 ** q) /\
                ~poly_divides [--a; &1] q
            ==> (exists q. poly p = poly ([--a; &1] ** q) /\ ~(poly q a = &0)) [sufficient5] by REWRITE_TAC [ARITH], sufficient6;
          qed by ASM_REWRITE_TAC [], part, part2, part3, hyp3, sufficient5;
        end;
        poly p = poly [] \/ ~(order a p = 0)
        ==> poly p = poly (poly_exp [--a; &1] (order a p) ** q) /\
            ~poly_divides [--a; &1] q
        ==> (exists q. poly p = poly ([--a; &1] ** q) /\ ~(poly q a = &0)) [sufficient4] by FIRST_ASSUM ((o) DISJ_CASES_TAC (SPEC `a:real`)), part, part2, part3, first, second;
      qed by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [ORDER_ROOT])), part, part2, part3, sufficient4;
    end;
    (forall a.
         exists q.
             poly p = poly (poly_exp [--a; &1] (order a p) ** q) /\
             ~poly_divides [--a; &1] q)
    ==> (exists q. poly p = poly ([--a; &1] ** q) /\ ~(poly q a = &0)) [sufficient2] by DISCH_THEN
      ((o) (X_CHOOSE_THEN `q:real list` MP_TAC)
         (SPEC `a:real`)), part, part2, part3, sufficient3;
  qed by MATCH_MP_TAC, sufficient2, fact;
qed by REWRITE_TAC [rsquarefree], sufficient;
|miz}));;

let POLY_SQUAREFREE_DECOMP = Miz3_inline.prove
 (`!p q d e r s.
        ~(poly (diff p) = poly []) /\
        (poly p = poly (q ** d)) /\
        (poly (diff p) = poly (e ** d)) /\
        (poly d = poly (r ** p ++ s ** diff p))
        ==> rsquarefree q /\ (!a. (poly q a = &0) <=> (poly p a = &0))`,
  ("@binding:Library/poly.ml:1120:4:POLY_SQUAREFREE_DECOMP:0", {miz|forall p q d e r s.
    ~(poly (poly_diff p) = poly []) /\
    poly p = poly (q ** d) /\
    poly (poly_diff p) = poly (e ** d) /\
    poly d = poly (r ** p ++ s ** poly_diff p)
    ==> rsquarefree q /\ (forall a. poly q a = &0 <=> poly p a = &0)
proof
  let p q d e r s be (real)list;
  now [sufficient]
    assume forall a. order a q = (if order a p = 0 then 0 else 1) [hyp];
    thus ~(poly (poly_diff p) = poly []) /\
    poly p = poly (q ** d) /\
    poly (poly_diff p) = poly (e ** d) /\
    poly d = poly (r ** p ++ s ** poly_diff p)
    ==> rsquarefree q /\ (forall a. poly q a = &0 <=> poly p a = &0)
    proof
      now [sufficient2]
        assume ~(poly (poly_diff p) = poly []) [hyp2];
        thus poly p = poly (q ** d) /\
        poly (poly_diff p) = poly (e ** d) /\
        poly d = poly (r ** p ++ s ** poly_diff p)
        ==> rsquarefree q /\ (forall a. poly q a = &0 <=> poly p a = &0)
        proof
          ~(poly p = poly []) [fact] by ASM_MESON_TAC [POLY_DIFF_ZERO], hyp, hyp2;
          now [sufficient3]
            assume poly p = poly (q ** d) [hyp3];
            thus rsquarefree q /\ (forall a. poly q a = &0 <=> poly p a = &0)
            proof
              now [sufficient6]
                assume ~(poly p = poly []) [hyp4];
                thus ~(poly (q ** d) = poly [])
                ==> rsquarefree q /\ (forall a. poly q a = &0 <=> poly (q ** d) a = &0)
                proof
                  ~(poly q = poly []) /\ ~(poly d = poly [])
                  ==> rsquarefree q /\ (forall a. poly q a = &0 <=> poly (q ** d) a = &0) [sufficient7]
                  proof
                    assume ~(poly q = poly []) /\ ~(poly d = poly []) [hyp5];
                    (forall a.
                         (if order a p = 0 then 0 else 1) = 0 \/
                         (if order a p = 0 then 0 else 1) = 1) /\
                    (forall a.
                         ~((if order a p = 0 then 0 else 1) = 0) <=> ~(order a p = 0)) [sufficient10]
                    proof
                      thus forall a.
                          (if order a p = 0 then 0 else 1) = 0 \/
                          (if order a p = 0 then 0 else 1) = 1
                      proof
                        let a be real;
                        cases;
                        suppose order a p = 0 [case_hyp3];
                        qed by REWRITE_TAC, case_hyp3;
                        suppose ~(order a p = 0) [case_hyp4];
                        qed by REWRITE_TAC, case_hyp4;
                      end;
                      thus forall a. ~((if order a p = 0 then 0 else 1) = 0) <=> ~(order a p = 0)
                      proof
                        let a be real;
                        cases;
                        suppose order a p = 0 [case_hyp];
                        qed by REWRITE_TAC, case_hyp;
                        suppose ~(order a p = 0) [case_hyp2];
                        qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [ARITH]), hyp, hyp2, hyp4, hyp5, case_hyp2;
                      end;
                    end;
                    rsquarefree q /\ (forall a. poly q a = &0 <=> poly p a = &0) [sufficient9] by ASM_REWRITE_TAC [rsquarefree; ORDER_ROOT], hyp, hyp2, hyp4, hyp5, sufficient10;
                    poly p = poly (q ** d)
                    ==> rsquarefree q /\ (forall a. poly q a = &0 <=> poly (q ** d) a = &0) [sufficient8] by DISCH_THEN ((o) SUBST_ALL_TAC SYM), hyp, hyp2, hyp4, hyp5, sufficient9;
                  qed by MATCH_MP_TAC, sufficient8, hyp3;
                qed by REWRITE_TAC [POLY_ENTIRE; DE_MORGAN_THM], sufficient7;
              end;
              ~(poly p = poly [])
              ==> ~(poly p = poly [])
              ==> rsquarefree q /\ (forall a. poly q a = &0 <=> poly p a = &0) [sufficient5] by DISCH_THEN (fun th -> then_ (ASM_REWRITE_TAC []) (ASSUME_TAC th)), hyp, hyp2, hyp3, sufficient6;
              ~(poly p = poly [])
              ==> rsquarefree q /\ (forall a. poly q a = &0 <=> poly p a = &0) [sufficient4] by DISCH_THEN (fun th -> then_ (MP_TAC th) (MP_TAC th)), hyp, hyp2, hyp3, sufficient5;
            qed by MATCH_MP_TAC, sufficient4, fact;
          end;
        qed by DISCH_THEN ((o) ASSUME_TAC CONJUNCT1), hyp, hyp2, fact, sufficient3;
      end;
    qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp, sufficient2;
  end;
qed by DISCH_THEN
  (fun th ->
     then_ (MP_TAC th)
       (ASSUME_TAC (MATCH_MP POLY_SQUAREFREE_DECOMP_ORDER th))), sufficient;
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
  ("@binding:Library/poly.ml:1153:4:POLY_NORMALIZE:0", {miz|forall p. poly (normalize p) = poly p
proof
  (poly (normalize []) = poly []) [base] by REWRITE_TAC [normalize; poly];
  now [step]
    let h be real;
    let t be (real)list;
    assume poly (normalize t) = poly t [hyp];
    thus poly (normalize (CONS h t)) = poly (CONS h t)
    proof
      poly
      (if normalize t = []
       then if h = &0 then [] else [h]
       else CONS h (normalize t)) =
      poly (CONS h t) [sufficient]
      proof
        cases;
        suppose h = &0 [case_hyp];
          poly (if normalize t = [] then [] else CONS (&0) (normalize t)) =
          poly (CONS (&0) t) [sufficient2]
          proof
            now [first]
              assume (normalize t = []) [hyp2];
              thus poly [] = poly (CONS (&0) t)
              proof
                forall x. &0 = &0 + x * poly t x [sufficient3]
                proof
                  poly (normalize t) = poly t ==> (forall x. &0 = &0 + x * poly t x) [sufficient4]
                  proof
                    forall x. &0 = &0 + x * poly (normalize t) x [sufficient5] by (ASM_REWRITE_TAC [poly] THEN REWRITE_TAC [REAL_MUL_RZERO; REAL_ADD_LID]), case_hyp, hyp2;
                  qed by DISCH_THEN ((o) SUBST1_TAC SYM), case_hyp, hyp2, sufficient5;
                qed by UNDISCH_TAC (parse_term "poly (normalize t) = poly t"), hyp, case_hyp, hyp2, sufficient4;
              qed by ASM_REWRITE_TAC [poly; FUN_EQ_THM], hyp, case_hyp, hyp2, sufficient3;
            end;
            poly (CONS (&0) (normalize t)) = poly (CONS (&0) t) [second] by ASM_REWRITE_TAC [poly; FUN_EQ_THM], hyp;
          qed by COND_CASES_TAC, hyp, case_hyp, first, second;
        qed by ASM_REWRITE_TAC [], hyp, case_hyp, sufficient2;
        suppose ~(h = &0) [case_hyp2];
          poly (if normalize t = [] then [h] else CONS h (normalize t)) =
          poly (CONS h t) [sufficient6]
          proof
            now [first2]
              assume (normalize t = []) [hyp4];
              thus poly [h] = poly (CONS h t)
              proof
                forall x. h + x * &0 = h + x * poly t x [sufficient7]
                proof
                  poly (normalize t) = poly t
                  ==> (forall x. h + x * &0 = h + x * poly t x) [sufficient8] by (DISCH_THEN ((o) SUBST1_TAC SYM) THEN ASM_REWRITE_TAC [poly]), case_hyp2, hyp4;
                qed by UNDISCH_TAC (parse_term "poly (normalize t) = poly t"), hyp, case_hyp2, hyp4, sufficient8;
              qed by ASM_REWRITE_TAC [poly; FUN_EQ_THM], hyp, case_hyp2, hyp4, sufficient7;
            end;
            poly (CONS h (normalize t)) = poly (CONS h t) [second2] by ASM_REWRITE_TAC [poly; FUN_EQ_THM], hyp;
          qed by COND_CASES_TAC, hyp, case_hyp2, first2, second2;
        qed by ASM_REWRITE_TAC [], hyp, case_hyp2, sufficient6;
      end;
    qed by REWRITE_TAC [normalize; poly], sufficient;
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
  ("@binding:Library/poly.ml:1169:4:DEGREE_ZERO:0", {miz|forall p. poly p = poly [] ==> degree p = 0
proof
  let p be (real)list;
  assume (poly p = poly []) [hyp];
  (normalize p = []) [first]
  proof
    (ALL (\c. c = &0) [] ==> normalize [] = []) [base] by REWRITE_TAC [normalize; ALL];
    now [step]
      let h be real;
      let t be (real)list;
      assume (ALL (\c. c = &0) t ==> normalize t = []) [hyp2];
      thus (ALL (\c. c = &0) (CONS h t) ==> normalize (CONS h t) = [])
      proof
        (h = &0 /\ ALL (\c. c = &0) t
        ==> (if normalize t = []
             then if h = &0 then [] else [h]
             else CONS h (normalize t)) =
            []) [sufficient5]
        proof
          assume h = &0 /\ ALL (\c. c = &0) t [hyp3];
          (normalize t = []) [sufficient7] by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp2, hyp3;
          ((if normalize t = [] then [] else CONS (&0) (normalize t)) = []) [sufficient6] by SUBGOAL_THEN `normalize t = []` (fun th -> REWRITE_TAC [th]), hyp2, hyp3, sufficient7;
        qed by ASM_REWRITE_TAC [], hyp2, hyp3, sufficient6;
      qed by REWRITE_TAC [normalize; ALL], sufficient5;
    end;
    (forall p. ALL (\c. c = &0) p ==> normalize p = []) [sufficient4] by LIST_INDUCT_TAC, base, step;
    (forall p. poly p = poly [] ==> normalize p = []) [sufficient3] by REWRITE_TAC [POLY_ZERO], sufficient4;
    (poly p = poly [] ==> normalize p = []) [sufficient2] by SPEC_TAC (`p:real list`, `p:real list`), sufficient3;
  qed by MATCH_MP_TAC, sufficient2, hyp;
  PRE (LENGTH ([] :(real)list)) = 0 [second] by REWRITE_TAC [LENGTH; PRE];
  PRE (LENGTH (normalize p)) = 0 [sufficient] by SUBGOAL_THEN `normalize p = []` SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [degree], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Tidier versions of finiteness of roots.                                   *)
(* ------------------------------------------------------------------------- *)

let POLY_ROOTS_FINITE_SET = Miz3_inline.prove
 (`!p. ~(poly p = poly []) ==> FINITE { x | poly p x = &0}`,
  ("@binding:Library/poly.ml:1185:4:POLY_ROOTS_FINITE_SET:0", {miz|forall p. ~(poly p = poly []) ==> FINITE {x | poly p x = &0}
proof
  let p be (real)list;
  ((((==>) :bool->bool->bool)
    (((?) :(num->bool)->bool)
     (\(N :num).
      (((?) :((num->real)->bool)->bool)
       (\(i :num->real).
        (((!) :(real->bool)->bool)
         (\(x :real).
          ((((==>) :bool->bool->bool)
            ((((=) :real->real->bool)
              (((poly :(real)list->real->real) (p :(real)list))
               (x :real)))
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((/\) :bool->bool->bool)
               ((((<) :num->num->bool) (n :num)) (N :num)))
              ((((=) :real->real->bool) (x :real))
               ((i :num->real) (n :num))))))))))))))
   ((FINITE :(real->bool)->bool)
    ((GSPEC :(real->bool)->real->bool)
     (\(v :real).
      (((?) :(real->bool)->bool)
       (\(x :real).
        ((((SETSPEC :real->bool->real->bool) (v :real))
          ((((=) :real->real->bool)
            (((poly :(real)list->real->real) (p :(real)list)) (x :real)))
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
         (x :real)))))))) [sufficient]
  proof
    now [sufficient2]
      let N be num;
      thus (exists i. forall x. poly p x = &0 ==> (exists n. n < N /\ x = i n))
      ==> FINITE {x | poly p x = &0}
      proof
        assume exists i. forall x. poly p x = &0 ==> (exists n. n < N /\ x = i n) [given];
        consider i such that forall x. poly p x = &0 ==> (exists n. n < N /\ x = i n) [given_fact] by MESON_TAC, given;
        exists t. FINITE t /\ {x | poly p x = &0} SUBSET t [sufficient3]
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
                qed by SUBGOAL_THEN (parse_term "{x:real | ?n. n < 0 /\\ (x = i n)} = {}")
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
                       "{x:real | ?n. n < SUC N /\\ (x = i n)} =\n                    (i N) INSERT {x:real | ?n. n < N /\\ (x = i n)}")
                    SUBST1_TAC, hyp, first, second;
                end;
              qed by INDUCT_TAC, base, step;
            qed by POP_ASSUM_LIST (K ALL_TAC), given_fact, sufficient5;
          qed by SPEC_TAC ((parse_term "N:num"), (parse_term "N:num")), given_fact, sufficient4;
          thus {x | poly p x = &0} SUBSET {x | exists n. n < N /\ x = i n} by ASM_REWRITE_TAC [SUBSET; IN_ELIM_THM], given_fact;
        end;
      qed by MATCH_MP_TAC FINITE_SUBSET, sufficient3;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN (parse_term "N:num") MP_TAC), sufficient2;
qed by REWRITE_TAC [POLY_ROOTS_FINITE], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Crude bound for polynomial.                                               *)
(* ------------------------------------------------------------------------- *)

let POLY_MONO = Miz3_inline.prove
 (`!x k p. abs(x) <= k ==> abs(poly p x) <= poly (MAP abs p) k`,
  ("@binding:Library/poly.ml:1209:4:POLY_MONO:0", {miz|forall x k p. abs x <= k ==> abs (poly p x) <= poly (MAP abs p) k
proof
  let x be real;
  let k be real;
  abs x <= k ==> (forall p. abs (poly p x) <= poly (MAP abs p) k) [sufficient]
  proof
    assume abs x <= k [hyp];
    abs (poly [] x) <= poly (MAP abs []) k [base] by REWRITE_TAC [poly; REAL_LE_REFL; MAP; REAL_ABS_0];
    now [step]
      let h be real;
      let t be (real)list;
      assume abs (poly t x) <= poly (MAP abs t) k [hyp2];
      thus abs (poly (CONS h t) x) <= poly (MAP abs (CONS h t)) k
      proof
        abs (h + x * poly t x) <= abs h + k * poly (MAP abs t) k [sufficient2]
        proof
          exists y.
              abs (h + x * poly t x) <= y /\ y <= abs h + k * poly (MAP abs t) k [sufficient3]
          proof
            take abs h + abs (x * poly t x);
            abs (x * poly t x) <= k * poly (MAP abs t) k [sufficient4]
            proof
              abs x * abs (poly t x) <= k * poly (MAP abs t) k [sufficient5]
              proof
                &0 <= abs x /\
                abs x <= k /\
                &0 <= abs (poly t x) /\
                abs (poly t x) <= poly (MAP abs t) k [sufficient6] by ASM_REWRITE_TAC [REAL_ABS_POS], hyp, hyp2;
              qed by MATCH_MP_TAC REAL_LE_MUL2, sufficient6;
            qed by REWRITE_TAC [REAL_ABS_MUL], sufficient5;
          qed by REWRITE_TAC [REAL_ABS_TRIANGLE; REAL_LE_LADD], sufficient4;
        qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient3;
      qed by REWRITE_TAC [poly; REAL_LE_REFL; MAP; REAL_ABS_0], sufficient2;
    end;
  qed by LIST_INDUCT_TAC, base, step;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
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
normalize (CONS h t) =
(\n. if n = [] then if h = &0 then [] else [h] else CONS h n)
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
     RATOR_CONV(RAND_CONV(RATOR_CONV(LAND_CONV REAL_RAT_EQ_CONV))) THENC
     norm_conv2)) tm in
  POLY_NORMALIZE_CONV;;

(* ------------------------------------------------------------------------- *)
(* Some theorems asserting that operations give non-nil results.             *)
(* ------------------------------------------------------------------------- *)

let NOT_POLY_CMUL_NIL = Miz3_inline.prove
 (`!h p. ~(p = []) ==> ~((h ## p) = [])`,
  ("@binding:Library/poly.ml:1293:4:NOT_POLY_CMUL_NIL:0", {miz|forall h p. ~(p = []) ==> ~(h ## p = [])
proof
  let h be real;
  ~(([] :(real)list) = ([] :(real)list))
  ==> ~(h ## ([] :(real)list) = ([] :(real)list)) [base] by SIMP_TAC [];
  now [step]
    let h' be real;
    let t be (real)list;
    thus ~(CONS h' t = []) ==> ~(h ## CONS h' t = []) by SIMP_TAC [poly_cmul; NOT_CONS_NIL];
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let NOT_POLY_MUL_NIL = Miz3_inline.prove
 (`!p1 p2. ~(p1 = []) /\ ~(p2 = []) ==> ~((p1 ** p2) = [])`,
  ("@binding:Library/poly.ml:1298:4:NOT_POLY_MUL_NIL:0", {miz|forall p1 p2. ~(p1 = []) /\ ~(p2 = []) ==> ~(p1 ** p2 = [])
proof
  forall p2.
      ~(([] :(real)list) = ([] :(real)list)) /\ ~(p2 = ([] :(real)list))
      ==> ~(([] :(real)list) ** p2 = ([] :(real)list)) [base] by SIMP_TAC [];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall p2. ~(t = []) /\ ~(p2 = []) ==> ~(t ** p2 = []) [hyp];
    thus forall p2. ~(CONS h t = []) /\ ~(p2 = []) ==> ~(CONS h t ** p2 = [])
    proof
      ~(CONS h t = ([] :(real)list)) /\
      ~(([] :(real)list) = ([] :(real)list))
      ==> ~(CONS h t ** ([] :(real)list) = ([] :(real)list)) [base2] by SIMP_TAC [];
      now [step2]
        let h' be real;
        let t' be (real)list;
        assume ~(CONS h t = []) /\ ~(t' = []) ==> ~(CONS h t ** t' = []) [hyp2];
        thus ~(CONS h t = []) /\ ~(CONS h' t' = [])
        ==> ~(CONS h t ** CONS h' t' = [])
        proof
          ~((if t = []
             then h ## CONS h' t'
             else h ## CONS h' t' ++ CONS (&0) (t ** CONS h' t')) =
            []) [sufficient]
          proof
            forall t.
                ~((if t = []
                   then h ## CONS h' t'
                   else h ## CONS h' t' ++ CONS (&0) (t ** CONS h' t')) =
                  []) [sufficient2]
            proof
              ~((if ([] :(real)list) = ([] :(real)list)
                 then h ## CONS h' t'
                 else h ## CONS h' t' ++ CONS (&0) (([] :(real)list) ** CONS h' t')) =
                ([] :(real)list)) [base3] by SIMP_TAC [poly_cmul; NOT_CONS_NIL];
              now [step3]
                let h'' be real;
                let t'' be (real)list;
                thus ~((if CONS h'' t'' = []
                   then h ## CONS h' t'
                   else h ## CONS h' t' ++ CONS (&0) (CONS h'' t'' ** CONS h' t')) =
                  []) by SIMP_TAC [poly_cmul; poly_add; NOT_CONS_NIL];
              end;
            qed by LIST_INDUCT_TAC, base3, step3;
          qed by SPEC_TAC ((parse_term "t:(real)list"), (parse_term "t:(real)list")), hyp, hyp2, sufficient2;
        qed by SIMP_TAC [poly_mul; NOT_CONS_NIL], hyp, hyp2, sufficient;
      end;
    qed by LIST_INDUCT_TAC, base2, step2;
  end;
qed by LIST_INDUCT_TAC, base, step;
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
             ==> ~((poly_exp:(real)list->num->(real)list) (t:(real)list)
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
  ("@binding:Library/poly.ml:1334:4:POLY_CMUL_LID:0", {miz|forall p. &1 ## p = p
proof
  (&1 ## [] = []) [base] by SIMP_TAC [poly_cmul];
  now [step]
    let h be real;
    let t be (real)list;
    assume &1 ## t = t [hyp];
    thus &1 ## CONS h t = CONS h t by (ASM_SIMP_TAC [poly_cmul] THEN SIMP_TAC [REAL_ARITH (parse_term "&1 * h = h")]), hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let POLY_MUL_LID = Miz3_inline.prove
 (`!p. [&1] ** p = p`,
  ("@binding:Library/poly.ml:1340:4:POLY_MUL_LID:0", {miz|forall p. [&1] ** p = p
proof
  set P = (\p:(real)list. [&1] ** p = p);
  (P []) [empty] by SIMP_TAC, poly_cmul, poly_mul;
  now [step]
    let h be real;
    let t be (real)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, POLY_CMUL_LID, poly_mul, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let POLY_MUL_RID = Miz3_inline.prove
 (`!p. p ** [&1] = p`,
  ("@binding:Library/poly.ml:1346:4:POLY_MUL_RID:0", {miz|forall p. p ** [&1] = p
proof
  ([] ** [&1] = []) [base] by SIMP_TAC [poly_mul];
  now [step]
    let h be real;
    let t be (real)list;
    assume t ** [&1] = t [hyp];
    thus CONS h t ** [&1] = CONS h t
    proof
      cases;
      suppose (t = []) [case_hyp];
      qed by ASM_SIMP_TAC
        [poly_mul;
        poly_cmul;
        poly_add;
        NOT_CONS_NIL;
        HD;
        TL;
        REAL_ARITH (parse_term "h + (real_of_num 0) = h");
        REAL_ARITH (parse_term "h * (real_of_num 1) = h")], hyp, case_hyp;
      suppose ~(t = []) [case_hyp2];
      qed by ASM_SIMP_TAC
        [poly_mul;
        poly_cmul;
        poly_add;
        NOT_CONS_NIL;
        HD;
        TL;
        REAL_ARITH (parse_term "h + (real_of_num 0) = h");
        REAL_ARITH (parse_term "h * (real_of_num 1) = h")], hyp, case_hyp2;
    end;
  end;
qed by LIST_INDUCT_TAC, base, step;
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
  ("@binding:Library/poly.ml:1390:4:TL_POLY_MUL_X:0", {miz|forall p. TL ([&0; &1] ** p) = p
proof
  (TL ([&0; &1] ** []) = []) [base] by (ONCE_REWRITE_TAC [poly_mul] THEN SIMP_TAC [NOT_CONS_NIL; poly_cmul; poly_add; TL; poly_mul]);
  now [step]
    let h be real;
    let t be (real)list;
    assume TL ([&0; &1] ** t) = t [hyp];
    thus TL ([&0; &1] ** CONS h t) = CONS h t
    proof
      TL
      (if [&1] = []
       then &0 ## CONS h t
       else &0 ## CONS h t ++ CONS (&0) ([&1] ** CONS h t)) =
      CONS h t [sufficient]
      proof
        TL (&0 ## CONS h t ++ CONS (&0) ([&1] ** CONS h t)) = CONS h t [sufficient2]
        proof
          TL (CONS (&0 * h) (&0 ## t) ++ CONS (&0) ([&1] ** CONS h t)) = CONS h t [sufficient3]
          proof
            TL
            (if CONS (&0) ([&1] ** CONS h t) = []
             then CONS (&0 * h) (&0 ## t)
             else CONS (&0 * h + HD (CONS (&0) ([&1] ** CONS h t)))
                  (&0 ## t ++ TL (CONS (&0) ([&1] ** CONS h t)))) =
            CONS h t [sufficient4]
            proof
              TL
              (CONS (&0 * h + HD (CONS (&0) ([&1] ** CONS h t)))
              (&0 ## t ++ TL (CONS (&0) ([&1] ** CONS h t)))) =
              CONS h t [sufficient5]
              proof
                &0 ## t ++ CONS h t = CONS h t [sufficient6]
                proof
                  forall h. &0 ## t ++ CONS h t = CONS h t [sufficient7]
                  proof
                    forall t h. &0 ## t ++ CONS h t = CONS h t [sufficient8]
                    proof
                      (forall h. &0 ## [] ++ [h] = [h]) [base2] by SIMP_TAC [poly_cmul; poly_add];
                      now [step2]
                        let h be real;
                        let t' be (real)list;
                        assume forall h. &0 ## t' ++ CONS h t' = CONS h t' [hyp2];
                        thus forall h'. &0 ## CONS h t' ++ CONS h' (CONS h t') = CONS h' (CONS h t') by ASM_SIMP_TAC
                          [poly_cmul;
                          poly_add;
                          NOT_CONS_NIL;
                          HD;
                          TL;
                          REAL_ARITH (parse_term "(&0) * h + h' = h'")], hyp, hyp2;
                      end;
                    qed by LIST_INDUCT_TAC, base2, step2;
                  qed by SPEC_TAC ((parse_term "t:(real)list"), (parse_term "t:(real)list")), hyp, sufficient8;
                qed by SPEC_TAC ((parse_term "h:real"), (parse_term "h:real")), hyp, sufficient7;
              qed by SIMP_TAC [TL; POLY_MUL_LID], hyp, sufficient6;
            qed by SIMP_TAC [NOT_CONS_NIL], hyp, sufficient5;
          qed by ONCE_REWRITE_TAC [poly_add], hyp, sufficient4;
        qed by ONCE_REWRITE_TAC [poly_cmul], hyp, sufficient3;
      qed by SIMP_TAC [NOT_CONS_NIL], hyp, sufficient2;
    qed by ONCE_REWRITE_TAC [poly_mul], hyp, sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let HD_POLY_MUL_X = Miz3_inline.prove
 (`!p. HD ([&0;&1] ** p) = &0`,
  ("@binding:Library/poly.ml:1407:4:HD_POLY_MUL_X:0", {miz|forall p. HD ([&0; &1] ** p) = &0
proof
  HD ([&0; &1] ** []) = &0 [base] by SIMP_TAC
    [poly_mul;
    NOT_CONS_NIL;
    poly_cmul;
    poly_add;
    HD;
    REAL_ARITH (parse_term "&0 * h + &0 = &0")];
  now [step]
    let h be real;
    let t be (real)list;
    assume HD ([&0; &1] ** t) = &0 [hyp];
    thus HD ([&0; &1] ** CONS h t) = &0 by SIMP_TAC
      [poly_mul;
      NOT_CONS_NIL;
      poly_cmul;
      poly_add;
      HD;
      REAL_ARITH (parse_term "&0 * h + &0 = &0")], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let TL_POLY_EXP_X_SUC = Miz3_inline.prove
 (`!n . TL (poly_exp [&0;&1] (SUC n)) = poly_exp [&0;&1] n`,
   ("@binding:Library/poly.ml:1413:4:TL_POLY_EXP_X_SUC:0", {miz|forall n. TL (poly_exp [&0; &1] (SUC n)) = poly_exp [&0; &1] n by SIMP_TAC [poly_exp; TL_POLY_MUL_X];
|miz}));;

let HD_POLY_EXP_X_SUC = Miz3_inline.prove
 (`!n . HD (poly_exp [&0;&1] (SUC n)) = &0`,
  ("@binding:Library/poly.ml:1417:4:HD_POLY_EXP_X_SUC:0", {miz|forall n. HD (poly_exp [&0; &1] (SUC n)) = &0
proof
  HD (poly_exp [&0; &1] (SUC 0)) = &0 [base] by SIMP_TAC
    [poly_exp;
    poly_add;
    HD;
    TL;
    poly_cmul;
    poly_mul;
    NOT_CONS_NIL;
    REAL_ARITH `&0 * &1 + &0 = &0`];
  now [step]
    let n be num;
    thus HD (poly_exp [&0; &1] (SUC (SUC n))) = &0 by SIMP_TAC [poly_exp; HD_POLY_MUL_X];
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let HD_POLY_ADD = Miz3_inline.prove
 (`!p1 p2. ~(p1 = []) /\ ~(p2 = []) ==> HD (p1 ++ p2) = (HD p1) + (HD p2)`,
   ("@binding:Library/poly.ml:1424:4:HD_POLY_ADD:0", {miz|forall p1 p2.
    ~(p1 = []) /\ ~(p2 = []) ==> HD (p1 ++ p2) = HD p1 + HD p2
proof
  set P = (\p1:(real)list. forall p2. ~(p1 = []) /\ ~(p2 = []) ==> HD (p1 ++ p2) = HD p1 + HD p2);
  (P []) [empty] by SIMP_TAC;
  now [step]
    let h be real;
    let t be (real)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, HD, poly_add, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let HD_POLY_CMUL = Miz3_inline.prove
 (`!x p . ~(p = []) ==> HD (x ## p) = x * (HD p)`,
  ("@binding:Library/poly.ml:1436:4:HD_POLY_CMUL:0", {miz|forall x p. ~(p = []) ==> HD (x ## p) = x * HD p
proof
  let x be real;
  ~(([] :(real)list) = ([] :(real)list))
  ==> HD (x ## ([] :(real)list)) = x * HD ([] :(real)list) [base] by SIMP_TAC [];
  now [step]
    let h be real;
    let t be (real)list;
    thus ~(CONS h t = []) ==> HD (x ## CONS h t) = x * HD (CONS h t) by SIMP_TAC [NOT_CONS_NIL; poly_cmul; HD];
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let TL_POLY_CMUL = Miz3_inline.prove
 (`!x p . ~(p = []) ==> TL (x ## p) = x ## (TL p)`,
  ("@binding:Library/poly.ml:1441:4:TL_POLY_CMUL:0", {miz|forall x p. ~(p = []) ==> TL (x ## p) = x ## TL p
proof
  let x be real;
  ~(([] :(real)list) = ([] :(real)list))
  ==> TL (x ## ([] :(real)list)) = x ## TL ([] :(real)list) [base] by SIMP_TAC [];
  now [step]
    let h be real;
    let t be (real)list;
    thus ~(CONS h t = []) ==> TL (x ## CONS h t) = x ## TL (CONS h t) by SIMP_TAC [NOT_CONS_NIL; poly_cmul; TL];
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let HD_POLY_MUL = Miz3_inline.prove
 (`!p1 p2 . ~(p1 = []) /\ ~(p2 = [])  ==> HD (p1 ** p2) = (HD p1) * (HD p2)`,
  ("@binding:Library/poly.ml:1446:4:HD_POLY_MUL:0", {miz|forall p1 p2.
    ~(p1 = []) /\ ~(p2 = []) ==> HD (p1 ** p2) = HD p1 * HD p2
proof
  forall p2.
      ~(([] :(real)list) = ([] :(real)list)) /\ ~(p2 = ([] :(real)list))
      ==> HD (([] :(real)list) ** p2) = HD ([] :(real)list) * HD p2 [base] by SIMP_TAC [];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall p2. ~(t = []) /\ ~(p2 = []) ==> HD (t ** p2) = HD t * HD p2 [hyp];
    thus forall p2.
        ~(CONS h t = []) /\ ~(p2 = [])
        ==> HD (CONS h t ** p2) = HD (CONS h t) * HD p2
    proof
      ~(CONS h t = ([] :(real)list)) /\
      ~(([] :(real)list) = ([] :(real)list))
      ==> HD (CONS h t ** ([] :(real)list)) =
          HD (CONS h t) * HD ([] :(real)list) [base2] by SIMP_TAC [];
      now [step2]
        let h' be real;
        let t' be (real)list;
        assume ~(CONS h t = []) /\ ~(t' = [])
        ==> HD (CONS h t ** t') = HD (CONS h t) * HD t' [hyp2];
        thus ~(CONS h t = []) /\ ~(CONS h' t' = [])
        ==> HD (CONS h t ** CONS h' t') = HD (CONS h t) * HD (CONS h' t')
        proof
          HD
          (if t = []
           then h ## CONS h' t'
           else h ## CONS h' t' ++ CONS (&0) (t ** CONS h' t')) =
          HD (CONS h t) * HD (CONS h' t') [sufficient]
          proof
            cases;
            suppose (t = []) [case_hyp];
            qed by ASM_SIMP_TAC [poly_cmul; HD], case_hyp;
            suppose ~(t = []) [case_hyp2];
            qed by (ASM_SIMP_TAC [poly_cmul; poly_add; NOT_CONS_NIL; HD] THEN REAL_ARITH_TAC), hyp, hyp2, case_hyp2;
          end;
        qed by SIMP_TAC [NOT_CONS_NIL; poly_mul], hyp, hyp2, sufficient;
      end;
    qed by LIST_INDUCT_TAC, base2, step2;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let HD_POLY_EXP = Miz3_inline.prove
 (`!n p . ~(p = []) ==> HD (poly_exp p n) = (HD p) pow n`,
  ("@binding:Library/poly.ml:1460:4:HD_POLY_EXP:0", {miz|forall n p. ~(p = []) ==> HD (poly_exp p n) = HD p pow n
proof
  forall p. ~(p = []) ==> HD (poly_exp p 0) = HD p pow 0 [base]
  proof
    ~(([] :(real)list) = ([] :(real)list))
    ==> HD [&1] = HD ([] :(real)list) pow 0 [base2] by SIMP_TAC [];
    now [step]
      let h be real;
      let t be (real)list;
      thus ~(CONS h t = []) ==> HD [&1] = HD (CONS h t) pow 0 by SIMP_TAC [HD; pow];
    end;
    forall p. ~(p = []) ==> HD [&1] = HD p pow 0 [sufficient] by LIST_INDUCT_TAC, base2, step;
  qed by SIMP_TAC [poly_exp], sufficient;
  now [step2]
    let n be num;
    assume forall p. ~(p = []) ==> HD (poly_exp p n) = HD p pow n [hyp2];
    thus forall p. ~(p = []) ==> HD (poly_exp p (SUC n)) = HD p pow SUC n
    proof
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
          (NIL :(real)list))))
       ((((=) :real->real->bool)
         ((HD :(real)list->real)
          (((poly_mul :(real)list->(real)list->(real)list) (NIL :(real)list))
           (((poly_exp :(real)list->num->(real)list) (NIL :(real)list))
            (n :num)))))
        (((real_pow :real->num->real)
          ((HD :(real)list->real) (NIL :(real)list)))
         ((SUC :num->num) (n :num))))) [base3] by SIMP_TAC [];
      now [step3]
        let h be real;
        let t be (real)list;
        assume ~(t = []) ==> HD (t ** poly_exp t n) = HD t pow SUC n [hyp3];
        thus ~(CONS h t = [])
        ==> HD (CONS h t ** poly_exp (CONS h t) n) = HD (CONS h t) pow SUC n
        proof
          HD
          (if t = []
           then h ## poly_exp [h] n
           else h ## poly_exp (CONS h t) n ++
                CONS (&0) (t ** poly_exp (CONS h t) n)) =
          h pow SUC n [sufficient3]
          proof
            cases;
            suppose (t = []) [case_hyp];
            qed by ASM_SIMP_TAC
              [HD_POLY_CMUL;
              NOT_POLY_CMUL_NIL;
              NOT_POLY_EXP_NIL;
              NOT_CONS_NIL;
              HD;
              GSYM pow], hyp2, case_hyp;
            suppose ~(t = []) [case_hyp2];
              h pow SUC n + &0 = h pow SUC n [sufficient4] by REAL_ARITH_TAC, hyp2, hyp3, case_hyp2;
            qed by ASM_SIMP_TAC
              [NOT_POLY_CMUL_NIL;
              NOT_POLY_EXP_NIL;
              NOT_CONS_NIL;
              HD_POLY_ADD;
              HD;
              HD_POLY_CMUL;
              GSYM pow], hyp2, hyp3, case_hyp2, sufficient4;
          end;
        qed by SIMP_TAC [HD; GSYM pow; NOT_CONS_NIL; poly_mul], hyp2, hyp3, sufficient3;
      end;
      forall p. ~(p = []) ==> HD (p ** poly_exp p n) = HD p pow SUC n [sufficient2] by LIST_INDUCT_TAC, base3, step3;
    qed by SIMP_TAC [poly_exp], hyp2, sufficient2;
  end;
qed by INDUCT_TAC, base, step2;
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
  ("@binding:Library/poly.ml:1494:4:POLY_ADD_NEUTRAL:0", {miz|forall x. neutral (++) ++ x = x by SIMP_TAC [POLY_ADD_IDENT; POLY_ADD_CLAUSES];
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
  ("@binding:Library/poly.ml:1546:4:POLY_CMUL_POLY_DIFF:0", {miz|forall p c. poly_diff (c ## p) = c ## poly_diff p
proof
  set P = (\p:(real)list. forall c. poly_diff (c ## p) = c ## poly_diff p);
  (P []) [empty] by SIMP_TAC, poly_cmul, poly_diff;
  now [step]
    let h be real;
    let t be (real)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, NOT_CONS_NIL, POLY_DIFF_AUX_POLY_CMUL, TL_POLY_CMUL, poly_cmul, poly_diff, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Theorems about the lengths of lists from the polynomial operations.       *)
(* ------------------------------------------------------------------------- *)

let POLY_CMUL_LENGTH = Miz3_inline.prove
 (`!c p. LENGTH (c ## p) =  LENGTH p`,
  ("@binding:Library/poly.ml:1556:4:POLY_CMUL_LENGTH:0", {miz|forall c p. LENGTH (c ## p) = LENGTH p
proof
  let c be real;
  LENGTH (c ## ([] :(real)list)) = LENGTH ([] :(real)list) [base] by SIMP_TAC [poly_cmul];
  now [step]
    let h be real;
    let t be (real)list;
    assume LENGTH (c ## t) = LENGTH t [hyp];
    thus LENGTH (c ## CONS h t) = LENGTH (CONS h t) by (SIMP_TAC [poly_cmul] THEN ASM_SIMP_TAC [LENGTH]), hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let POLY_ADD_LENGTH = Miz3_inline.prove
 (`!p q. LENGTH (p ++ q) =  MAX (LENGTH p) (LENGTH q)`,
  ("@binding:Library/poly.ml:1563:4:POLY_ADD_LENGTH:0", {miz|forall p q. LENGTH (p ++ q) = MAX (LENGTH p) (LENGTH q)
proof
  forall q.
      LENGTH (([] :(real)list) ++ q) =
      MAX (LENGTH ([] :(real)list)) (LENGTH q) [base] by (SIMP_TAC [poly_add; LENGTH] THEN ARITH_TAC);
  now [step]
    let h be real;
    let t be (real)list;
    assume forall q. LENGTH (t ++ q) = MAX (LENGTH t) (LENGTH q) [hyp];
    thus forall q. LENGTH (CONS h t ++ q) = MAX (LENGTH (CONS h t)) (LENGTH q)
    proof
      LENGTH (CONS h t ++ ([] :(real)list)) =
      MAX (LENGTH (CONS h t)) (LENGTH ([] :(real)list)) [base2]
      proof
        SUC (LENGTH t) = MAX (SUC (LENGTH t)) 0 [sufficient] by ARITH_TAC, hyp;
      qed by SIMP_TAC [poly_add; LENGTH], hyp, sufficient;
      now [step2]
        let h' be real;
        let t' be (real)list;
        assume LENGTH (CONS h t ++ t') = MAX (LENGTH (CONS h t)) (LENGTH t') [hyp2];
        thus LENGTH (CONS h t ++ CONS h' t') =
        MAX (LENGTH (CONS h t)) (LENGTH (CONS h' t'))
        proof
          LENGTH
          (if CONS h' t' = []
           then CONS h t
           else CONS (h + HD (CONS h' t')) (t ++ TL (CONS h' t'))) =
          MAX (SUC (LENGTH t)) (SUC (LENGTH t')) [sufficient2]
          proof
            LENGTH
            (if false
             then CONS h t
             else CONS (h + HD (CONS h' t')) (t ++ TL (CONS h' t'))) =
            MAX (SUC (LENGTH t)) (SUC (LENGTH t')) [sufficient3]
            proof
              SUC (LENGTH (t ++ t')) = MAX (SUC (LENGTH t)) (SUC (LENGTH t')) [sufficient4]
              proof
                SUC (MAX (LENGTH t) (LENGTH t')) =
                MAX (SUC (LENGTH t)) (SUC (LENGTH t')) [sufficient5]
                proof
                  SUC (if LENGTH t > LENGTH t' then LENGTH t else LENGTH t') =
                  (if SUC (LENGTH t) > SUC (LENGTH t')
                   then SUC (LENGTH t)
                   else SUC (LENGTH t')) [sufficient6]
                  proof
                    cases;
                    suppose LENGTH t > LENGTH t' [case_hyp];
                    qed by ASM_SIMP_TAC [ARITH_RULE (parse_term "x > y ==> (SUC x) > (SUC y)")], case_hyp;
                    suppose ~(LENGTH t > LENGTH t') [case_hyp2];
                    qed by ASM_SIMP_TAC [ARITH_RULE (parse_term "~(x > y) ==> ~((SUC x) > (SUC y))")], case_hyp2;
                  end;
                qed by ONCE_REWRITE_TAC
                  [ARITH_RULE (parse_term "MAX x y = if (x > y) then x else y")], hyp, hyp2, sufficient6;
              qed by ASM_SIMP_TAC [], hyp, hyp2, sufficient5;
            qed by SIMP_TAC [HD; TL; LENGTH], hyp, hyp2, sufficient4;
          qed by ONCE_REWRITE_TAC [NOT_CONS_NIL], hyp, hyp2, sufficient3;
        qed by SIMP_TAC [poly_add; LENGTH], hyp, hyp2, sufficient2;
      end;
    qed by LIST_INDUCT_TAC, base2, step2;
  end;
qed by LIST_INDUCT_TAC, base, step;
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
   ("@binding:Library/poly.ml:1605:4:POLY_MUL_LENGTH2:0", {miz|forall q p. ~(q = []) ==> LENGTH (p ** q) >= LENGTH p
proof
  set P = (\q:(real)list. forall p. ~(q = []) ==> LENGTH (p ** q) >= LENGTH p);
  (P []) [empty] by SIMP_TAC;
  now [step]
    let h be real;
    let t be (real)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, POLY_MUL_LENGTH, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let POLY_EXP_X_LENGTH = Miz3_inline.prove
 (`!n. LENGTH (poly_exp [&0;&1] n) = SUC n`,
  ("@binding:Library/poly.ml:1609:4:POLY_EXP_X_LENGTH:0", {miz|forall n. LENGTH (poly_exp [&0; &1] n) = SUC n
proof
  LENGTH (poly_exp [&0; &1] 0) = SUC 0 [base] by ASM_SIMP_TAC
    [poly_exp;
    LENGTH;
    POLY_EXP_X_REC;
    ARITH_RULE `(SUC x) = (SUC y) <=> x = y`];
  now [step]
    let n be num;
    assume LENGTH (poly_exp [&0; &1] n) = SUC n [hyp];
    thus LENGTH (poly_exp [&0; &1] (SUC n)) = SUC (SUC n) by ASM_SIMP_TAC
      [poly_exp;
      LENGTH;
      POLY_EXP_X_REC;
      ARITH_RULE `(SUC x) = (SUC y) <=> x = y`], hyp;
  end;
qed by INDUCT_TAC, base, step;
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
  ("@binding:Library/poly.ml:1674:4:ITERATE_RADD_POLYADD:0", {miz|forall n x f.
    iterate (+) (0..n) (\i. poly (f i) x) =
    poly (iterate (++) (0..n) f) x
proof
  forall x f.
      iterate (+) (0..0) (\i. poly (f i) x) =
      poly (iterate (++) (0..0) f) x [base] by ASM_SIMP_TAC
    [ITERATE_CLAUSES_NUMSEG;
    MONOIDAL_REAL_ADD;
    MONOIDAL_POLY_ADD;
    LE_0;
    POLY_ADD];
  now [step]
    let n be num;
    assume forall x f.
        iterate (+) (0..n) (\i. poly (f i) x) =
        poly (iterate (++) (0..n) f) x [hyp];
    thus forall x f.
        iterate (+) (0..SUC n) (\i. poly (f i) x) =
        poly (iterate (++) (0..SUC n) f) x by ASM_SIMP_TAC
      [ITERATE_CLAUSES_NUMSEG;
      MONOIDAL_REAL_ADD;
      MONOIDAL_POLY_ADD;
      LE_0;
      POLY_ADD], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now we're finished with polynomials...                                    *)
(* ------------------------------------------------------------------------- *)

do_list reduce_interface
 ["divides",`poly_divides:real list->real list->bool`;
  "exp",`poly_exp:real list -> num -> real list`;
  "diff",`poly_diff:real list->real list`];;

unparse_as_infix "exp";;

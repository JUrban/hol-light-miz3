(* ========================================================================= *)
(* Theory of integers.                                                       *)
(*                                                                           *)
(* The integers are carved out of the real numbers; hence all the            *)
(* universal theorems can be derived trivially from the real analog.         *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(* ========================================================================= *)

needs "calc_rat.ml";;

(* ------------------------------------------------------------------------- *)
(* Representing predicate. The "is_int" variant is useful for backwards      *)
(* compatibility with former definition of "is_int" constant, now removed.   *)
(* ------------------------------------------------------------------------- *)

let integer = new_definition
  `integer(x) <=> ?n. abs(x) = &n`;;

let is_int = Miz3_inline.prove
 (`integer(x) <=> ?n. x = &n \/ x = -- &n`,
  ("@binding:int.ml:23:4:is_int:0", {miz|parameter x be real;
integer x <=> (exists n. x = &n \/ x = -- &n)
proof
  (exists n. abs x = &n) <=> (exists n. x = &n \/ x = -- &n) [sufficient]
  proof
    (\n. abs x = &n) = (\n. x = &n \/ x = -- &n) [sufficient2]
    proof
      now [sufficient3]
        let n be num;
        thus abs x = &n <=> x = &n \/ x = -- &n by REAL_ARITH_TAC;
      end;
    qed by ABS_TAC, sufficient3;
  qed by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [integer], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Type of integers.                                                         *)
(* ------------------------------------------------------------------------- *)

let int_tybij = new_type_definition "int" ("int_of_real","real_of_int")
 (Miz3_inline.prove(`?x. integer x`,
       ("@binding:int.ml:32:1:__miz3_local_1746:0", {miz|exists x. integer x
proof
  take &0;
qed by REWRITE_TAC [is_int; REAL_OF_NUM_EQ; EXISTS_OR_THM; GSYM EXISTS_REFL];
|miz})));;

let int_abstr,int_rep =
  ((Miz3_inline.theorem "@binding:int.ml:36:4:int_abstr:0" {miz|parameter a be int;
(int_of_real:real->int) ((real_of_int:int->real) (a:int)) = (a:int) [1] by exec_tactic "ACCEPT_TAC (SPEC_ALL (CONJUNCT1 int_tybij))";
|miz}),(Miz3_inline.theorem "@binding:int.ml:36:14:int_rep:0" {miz|parameter r be real;
(integer:real->bool) (r:real) =
(real_of_int:int->real) ((int_of_real:real->int) (r:real)) =
(r:real) [1] by exec_tactic "ACCEPT_TAC (SPEC_ALL (CONJUNCT2 int_tybij))";
|miz}));;

let dest_int_rep = Miz3_inline.prove
 (`!i. ?n. (real_of_int i = &n) \/ (real_of_int i = --(&n))`,
  ("@binding:int.ml:39:4:dest_int_rep:0", {miz|forall i. exists n. real_of_int i = &n \/ real_of_int i = -- &n by REWRITE_TAC [GSYM is_int; int_rep; int_abstr];
|miz}));;

let INTEGER_REAL_OF_INT = Miz3_inline.prove
 (`!x. integer(real_of_int x)`,
  ("@binding:int.ml:43:4:INTEGER_REAL_OF_INT:0", {miz|forall x. integer (real_of_int x) by MESON_TAC [int_tybij];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* We want the following too.                                                *)
(* ------------------------------------------------------------------------- *)

let int_eq = Miz3_inline.prove
 (`!x y. (x = y) <=> (real_of_int x = real_of_int y)`,
  ("@binding:int.ml:51:4:int_eq:0", {miz|forall x y. x = y <=> real_of_int x = real_of_int y
proof
  let x y be int;
  now [forward]
    assume x = y [hyp];
    thus real_of_int x = real_of_int y by ASM_REWRITE_TAC [], hyp;
  end;
  now [backward]
    assume real_of_int x = real_of_int y [hyp2];
    thus x = y
    proof
      int_of_real (real_of_int x) = int_of_real (real_of_int y) [fact] by AP_TERM `int_of_real`, hyp2;
      int_of_real (real_of_int x) = int_of_real (real_of_int y) ==> x = y [sufficient] by REWRITE_TAC [int_abstr];
    qed by MATCH_MP_TAC, sufficient, fact;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Set up interface map.                                                     *)
(* ------------------------------------------------------------------------- *)

do_list overload_interface
 ["+",`int_add:int->int->int`; "-",`int_sub:int->int->int`;
  "*",`int_mul:int->int->int`; "<",`int_lt:int->int->bool`;
  "<=",`int_le:int->int->bool`; ">",`int_gt:int->int->bool`;
  ">=",`int_ge:int->int->bool`; "--",`int_neg:int->int`;
  "pow",`int_pow:int->num->int`; "abs",`int_abs:int->int`;
  "max",`int_max:int->int->int`; "min",`int_min:int->int->int`;
  "&",`int_of_num:num->int`];;

let prioritize_int() = prioritize_overload(mk_type("int",[]));;

(* ------------------------------------------------------------------------- *)
(* Definitions and closure derivations of all operations but "inv" and "/".  *)
(* ------------------------------------------------------------------------- *)

let int_le = new_definition
  `x <= y <=> (real_of_int x) <= (real_of_int y)`;;

let int_lt = new_definition
  `x < y <=> (real_of_int x) < (real_of_int y)`;;

let int_ge = new_definition
  `x >= y <=> (real_of_int x) >= (real_of_int y)`;;

let int_gt = new_definition
  `x > y <=> (real_of_int x) > (real_of_int y)`;;

let int_of_num = new_definition
  `&n = int_of_real(real_of_num n)`;;

let int_of_num_th = Miz3_inline.prove
 (`!n. real_of_int(int_of_num n) = real_of_num n`,
  ("@binding:int.ml:91:4:int_of_num_th:0", {miz|forall n. real_of_int (&n) = &n by REWRITE_TAC [int_of_num; GSYM int_rep; is_int; REAL_OF_NUM_EQ; EXISTS_OR_THM; GSYM EXISTS_REFL];
|miz}));;

let int_neg = new_definition
 `--i = int_of_real(--(real_of_int i))`;;

let int_neg_th = Miz3_inline.prove
 (`!x. real_of_int(int_neg x) = --(real_of_int x)`,
  ("@binding:int.ml:99:4:int_neg_th:0", {miz|forall x. real_of_int (--x) = --real_of_int x
proof
  forall x. exists n. --real_of_int x = &n \/ --real_of_int x = -- &n [sufficient]
  proof
    let x be int;
    now [first]
      let n be num;
      assume real_of_int x = &n [hyp];
      thus exists n. --real_of_int x = &n \/ --real_of_int x = -- &n by ASM_REWRITE_TAC
        [REAL_NEG_NEG;
        EXISTS_OR_THM;
        REAL_EQ_NEG2;
        REAL_OF_NUM_EQ;
        GSYM EXISTS_REFL], hyp;
    end;
    now [second]
      let n be num;
      assume real_of_int x = -- &n [hyp2];
      thus exists n. --real_of_int x = &n \/ --real_of_int x = -- &n by ASM_REWRITE_TAC
        [REAL_NEG_NEG;
        EXISTS_OR_THM;
        REAL_EQ_NEG2;
        REAL_OF_NUM_EQ;
        GSYM EXISTS_REFL], hyp2;
    end;
  qed by STRIP_ASSUME_TAC (SPEC `x:int` dest_int_rep), first, second;
qed by REWRITE_TAC [int_neg; GSYM int_rep; is_int], sufficient;
|miz}));;

let int_add = new_definition
 `x + y = int_of_real((real_of_int x) + (real_of_int y))`;;

let int_add_th = Miz3_inline.prove
 (`!x y. real_of_int(x + y) = (real_of_int x) + (real_of_int y)`,
  ("@binding:int.ml:109:4:int_add_th:0", {miz|forall x y. real_of_int (x + y) = real_of_int x + real_of_int y
proof
  forall x y.
      exists n.
          real_of_int x + real_of_int y = &n \/
          real_of_int x + real_of_int y = -- &n [sufficient]
  proof
    let x y be int;
    now [first]
      let m be num;
      assume real_of_int x = &m [hyp];
      thus exists n.
          real_of_int x + real_of_int y = &n \/
          real_of_int x + real_of_int y = -- &n
      proof
        now [first2]
          let n be num;
          assume real_of_int y = &n [hyp2];
          thus exists n.
              real_of_int x + real_of_int y = &n \/
              real_of_int x + real_of_int y = -- &n by (ASM_REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; EXISTS_OR_THM] THEN REWRITE_TAC [GSYM EXISTS_REFL]), hyp, hyp2;
        end;
        now [second]
          let n be num;
          assume real_of_int y = -- &n [hyp3];
          thus exists n.
              real_of_int x + real_of_int y = &n \/
              real_of_int x + real_of_int y = -- &n
          proof
            ((((\/) :bool->bool->bool)
              (((?) :(num->bool)->bool)
               (\(n' :num).
                ((((=) :real->real->bool)
                  (((real_add :real->real->real)
                    ((real_of_num :num->real) (m :num)))
                   ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                 ((real_of_num :num->real) (n' :num))))))
             (((?) :(num->bool)->bool)
              (\(n' :num).
               ((((=) :real->real->bool)
                 (((real_add :real->real->real)
                   ((real_of_num :num->real) (m :num)))
                  ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                ((real_neg :real->real) ((real_of_num :num->real) (n' :num))))))) [sufficient2]
            proof
              ((((==>) :bool->bool->bool)
                ((((<=) :num->num->bool) (m :num)) (n :num)))
               ((((\/) :bool->bool->bool)
                 (((?) :(num->bool)->bool)
                  (\(n' :num).
                   ((((=) :real->real->bool)
                     (((real_add :real->real->real)
                       ((real_of_num :num->real) (m :num)))
                      ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                    ((real_of_num :num->real) (n' :num))))))
                (((?) :(num->bool)->bool)
                 (\(n' :num).
                  ((((=) :real->real->bool)
                    (((real_add :real->real->real)
                      ((real_of_num :num->real) (m :num)))
                     ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                   ((real_neg :real->real) ((real_of_num :num->real) (n' :num)))))))) [first3]
              proof
                ((((==>) :bool->bool->bool)
                  (((?) :(num->bool)->bool)
                   (\(d :num).
                    ((((=) :num->num->bool) (n :num))
                     ((((+) :num->num->num) (m :num)) (d :num))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(num->bool)->bool)
                    (\(n' :num).
                     ((((=) :real->real->bool)
                       (((real_add :real->real->real)
                         ((real_of_num :num->real) (m :num)))
                        ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                      ((real_of_num :num->real) (n' :num))))))
                  (((?) :(num->bool)->bool)
                   (\(n' :num).
                    ((((=) :real->real->bool)
                      (((real_add :real->real->real)
                        ((real_of_num :num->real) (m :num)))
                       ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                     ((real_neg :real->real) ((real_of_num :num->real) (n' :num)))))))) [sufficient3]
                proof
                  now [sufficient4]
                    let d be num;
                    thus ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(n' :num).
                        ((((=) :real->real->bool)
                          (((real_add :real->real->real)
                            ((real_of_num :num->real) (m :num)))
                           ((real_neg :real->real)
                            ((real_of_num :num->real)
                             ((((+) :num->num->num) (m :num)) (d :num))))))
                         ((real_of_num :num->real) (n' :num))))))
                     (((?) :(num->bool)->bool)
                      (\(n' :num).
                       ((((=) :real->real->bool)
                         (((real_add :real->real->real)
                           ((real_of_num :num->real) (m :num)))
                          ((real_neg :real->real)
                           ((real_of_num :num->real)
                            ((((+) :num->num->num) (m :num)) (d :num))))))
                        ((real_neg :real->real) ((real_of_num :num->real) (n' :num))))))) by (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; OR_EXISTS_THM; REAL_NEG_ADD] THEN TRY (then_ (EXISTS_TAC `d:num`) REAL_ARITH_TAC)), hyp, hyp3;
                  end;
                qed by DISCH_THEN (X_CHOOSE_THEN `d:num` SUBST1_TAC), hyp, hyp3, sufficient4;
              qed by REWRITE_TAC [LE_EXISTS], sufficient3;
              ((((==>) :bool->bool->bool)
                ((((<=) :num->num->bool) (n :num)) (m :num)))
               ((((\/) :bool->bool->bool)
                 (((?) :(num->bool)->bool)
                  (\(n' :num).
                   ((((=) :real->real->bool)
                     (((real_add :real->real->real)
                       ((real_of_num :num->real) (m :num)))
                      ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                    ((real_of_num :num->real) (n' :num))))))
                (((?) :(num->bool)->bool)
                 (\(n' :num).
                  ((((=) :real->real->bool)
                    (((real_add :real->real->real)
                      ((real_of_num :num->real) (m :num)))
                     ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                   ((real_neg :real->real) ((real_of_num :num->real) (n' :num)))))))) [second2]
              proof
                ((((==>) :bool->bool->bool)
                  (((?) :(num->bool)->bool)
                   (\(d :num).
                    ((((=) :num->num->bool) (m :num))
                     ((((+) :num->num->num) (n :num)) (d :num))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(num->bool)->bool)
                    (\(n' :num).
                     ((((=) :real->real->bool)
                       (((real_add :real->real->real)
                         ((real_of_num :num->real) (m :num)))
                        ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                      ((real_of_num :num->real) (n' :num))))))
                  (((?) :(num->bool)->bool)
                   (\(n' :num).
                    ((((=) :real->real->bool)
                      (((real_add :real->real->real)
                        ((real_of_num :num->real) (m :num)))
                       ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                     ((real_neg :real->real) ((real_of_num :num->real) (n' :num)))))))) [sufficient5]
                proof
                  now [sufficient6]
                    let d be num;
                    thus ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(n' :num).
                        ((((=) :real->real->bool)
                          (((real_add :real->real->real)
                            ((real_of_num :num->real)
                             ((((+) :num->num->num) (n :num)) (d :num))))
                           ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                         ((real_of_num :num->real) (n' :num))))))
                     (((?) :(num->bool)->bool)
                      (\(n' :num).
                       ((((=) :real->real->bool)
                         (((real_add :real->real->real)
                           ((real_of_num :num->real)
                            ((((+) :num->num->num) (n :num)) (d :num))))
                          ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                        ((real_neg :real->real) ((real_of_num :num->real) (n' :num))))))) by (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; OR_EXISTS_THM; REAL_NEG_ADD] THEN TRY (then_ (EXISTS_TAC `d:num`) REAL_ARITH_TAC)), hyp, hyp3;
                  end;
                qed by DISCH_THEN (X_CHOOSE_THEN `d:num` SUBST1_TAC), hyp, hyp3, sufficient6;
              qed by REWRITE_TAC [LE_EXISTS], sufficient5;
            qed by DISJ_CASES_THEN MP_TAC
              (SPECL [`m:num`; `n:num`] LE_CASES), hyp, hyp3, first3, second2;
          qed by ASM_REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; EXISTS_OR_THM], hyp, hyp3, sufficient2;
        end;
      qed by X_CHOOSE_THEN `n:num` DISJ_CASES_TAC
        (SPEC `y:int` dest_int_rep), hyp, first2, second;
    end;
    now [second3]
      let m be num;
      assume real_of_int x = -- &m [hyp4];
      thus exists n.
          real_of_int x + real_of_int y = &n \/
          real_of_int x + real_of_int y = -- &n
      proof
        now [first4]
          let n be num;
          assume real_of_int y = &n [hyp5];
          thus exists n.
              real_of_int x + real_of_int y = &n \/
              real_of_int x + real_of_int y = -- &n
          proof
            ((((\/) :bool->bool->bool)
              (((?) :(num->bool)->bool)
               (\(n' :num).
                ((((=) :real->real->bool)
                  (((real_add :real->real->real)
                    ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                   ((real_of_num :num->real) (n :num))))
                 ((real_of_num :num->real) (n' :num))))))
             (((?) :(num->bool)->bool)
              (\(n' :num).
               ((((=) :real->real->bool)
                 (((real_add :real->real->real)
                   ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                  ((real_of_num :num->real) (n :num))))
                ((real_neg :real->real) ((real_of_num :num->real) (n' :num))))))) [sufficient7]
            proof
              ((((==>) :bool->bool->bool)
                ((((<=) :num->num->bool) (m :num)) (n :num)))
               ((((\/) :bool->bool->bool)
                 (((?) :(num->bool)->bool)
                  (\(n' :num).
                   ((((=) :real->real->bool)
                     (((real_add :real->real->real)
                       ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                      ((real_of_num :num->real) (n :num))))
                    ((real_of_num :num->real) (n' :num))))))
                (((?) :(num->bool)->bool)
                 (\(n' :num).
                  ((((=) :real->real->bool)
                    (((real_add :real->real->real)
                      ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                     ((real_of_num :num->real) (n :num))))
                   ((real_neg :real->real) ((real_of_num :num->real) (n' :num)))))))) [first5]
              proof
                ((((==>) :bool->bool->bool)
                  (((?) :(num->bool)->bool)
                   (\(d :num).
                    ((((=) :num->num->bool) (n :num))
                     ((((+) :num->num->num) (m :num)) (d :num))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(num->bool)->bool)
                    (\(n' :num).
                     ((((=) :real->real->bool)
                       (((real_add :real->real->real)
                         ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                        ((real_of_num :num->real) (n :num))))
                      ((real_of_num :num->real) (n' :num))))))
                  (((?) :(num->bool)->bool)
                   (\(n' :num).
                    ((((=) :real->real->bool)
                      (((real_add :real->real->real)
                        ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                       ((real_of_num :num->real) (n :num))))
                     ((real_neg :real->real) ((real_of_num :num->real) (n' :num)))))))) [sufficient8]
                proof
                  now [sufficient9]
                    let d be num;
                    thus ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(n' :num).
                        ((((=) :real->real->bool)
                          (((real_add :real->real->real)
                            ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                           ((real_of_num :num->real)
                            ((((+) :num->num->num) (m :num)) (d :num)))))
                         ((real_of_num :num->real) (n' :num))))))
                     (((?) :(num->bool)->bool)
                      (\(n' :num).
                       ((((=) :real->real->bool)
                         (((real_add :real->real->real)
                           ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                          ((real_of_num :num->real)
                           ((((+) :num->num->num) (m :num)) (d :num)))))
                        ((real_neg :real->real) ((real_of_num :num->real) (n' :num))))))) by (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; OR_EXISTS_THM; REAL_NEG_ADD] THEN TRY (then_ (EXISTS_TAC `d:num`) REAL_ARITH_TAC)), hyp4, hyp5;
                  end;
                qed by DISCH_THEN (X_CHOOSE_THEN `d:num` SUBST1_TAC), hyp4, hyp5, sufficient9;
              qed by REWRITE_TAC [LE_EXISTS], sufficient8;
              ((((==>) :bool->bool->bool)
                ((((<=) :num->num->bool) (n :num)) (m :num)))
               ((((\/) :bool->bool->bool)
                 (((?) :(num->bool)->bool)
                  (\(n' :num).
                   ((((=) :real->real->bool)
                     (((real_add :real->real->real)
                       ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                      ((real_of_num :num->real) (n :num))))
                    ((real_of_num :num->real) (n' :num))))))
                (((?) :(num->bool)->bool)
                 (\(n' :num).
                  ((((=) :real->real->bool)
                    (((real_add :real->real->real)
                      ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                     ((real_of_num :num->real) (n :num))))
                   ((real_neg :real->real) ((real_of_num :num->real) (n' :num)))))))) [second4]
              proof
                ((((==>) :bool->bool->bool)
                  (((?) :(num->bool)->bool)
                   (\(d :num).
                    ((((=) :num->num->bool) (m :num))
                     ((((+) :num->num->num) (n :num)) (d :num))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(num->bool)->bool)
                    (\(n' :num).
                     ((((=) :real->real->bool)
                       (((real_add :real->real->real)
                         ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                        ((real_of_num :num->real) (n :num))))
                      ((real_of_num :num->real) (n' :num))))))
                  (((?) :(num->bool)->bool)
                   (\(n' :num).
                    ((((=) :real->real->bool)
                      (((real_add :real->real->real)
                        ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                       ((real_of_num :num->real) (n :num))))
                     ((real_neg :real->real) ((real_of_num :num->real) (n' :num)))))))) [sufficient10]
                proof
                  now [sufficient11]
                    let d be num;
                    thus ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(n' :num).
                        ((((=) :real->real->bool)
                          (((real_add :real->real->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((((+) :num->num->num) (n :num)) (d :num)))))
                           ((real_of_num :num->real) (n :num))))
                         ((real_of_num :num->real) (n' :num))))))
                     (((?) :(num->bool)->bool)
                      (\(n' :num).
                       ((((=) :real->real->bool)
                         (((real_add :real->real->real)
                           ((real_neg :real->real)
                            ((real_of_num :num->real)
                             ((((+) :num->num->num) (n :num)) (d :num)))))
                          ((real_of_num :num->real) (n :num))))
                        ((real_neg :real->real) ((real_of_num :num->real) (n' :num))))))) by (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; OR_EXISTS_THM; REAL_NEG_ADD] THEN TRY (then_ (EXISTS_TAC `d:num`) REAL_ARITH_TAC)), hyp4, hyp5;
                  end;
                qed by DISCH_THEN (X_CHOOSE_THEN `d:num` SUBST1_TAC), hyp4, hyp5, sufficient11;
              qed by REWRITE_TAC [LE_EXISTS], sufficient10;
            qed by DISJ_CASES_THEN MP_TAC
              (SPECL [`m:num`; `n:num`] LE_CASES), hyp4, hyp5, first5, second4;
          qed by ASM_REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; EXISTS_OR_THM], hyp4, hyp5, sufficient7;
        end;
        now [second5]
          let n be num;
          assume real_of_int y = -- &n [hyp6];
          thus exists n.
              real_of_int x + real_of_int y = &n \/
              real_of_int x + real_of_int y = -- &n
          proof
            ((((\/) :bool->bool->bool)
              (((?) :(num->bool)->bool)
               (\(n' :num).
                ((((=) :real->real->bool)
                  (((real_add :real->real->real)
                    ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                   ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                 ((real_of_num :num->real) (n' :num))))))
             (((?) :(num->bool)->bool)
              (\(n' :num).
               ((((=) :real->real->bool)
                 (((real_add :real->real->real)
                   ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                  ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                ((real_neg :real->real) ((real_of_num :num->real) (n' :num))))))) [sufficient12]
            proof
              ((((==>) :bool->bool->bool)
                ((((<=) :num->num->bool) (m :num)) (n :num)))
               ((((\/) :bool->bool->bool)
                 (((?) :(num->bool)->bool)
                  (\(n' :num).
                   ((((=) :real->real->bool)
                     (((real_add :real->real->real)
                       ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                      ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                    ((real_of_num :num->real) (n' :num))))))
                (((?) :(num->bool)->bool)
                 (\(n' :num).
                  ((((=) :real->real->bool)
                    (((real_add :real->real->real)
                      ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                     ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                   ((real_neg :real->real) ((real_of_num :num->real) (n' :num)))))))) [first6]
              proof
                ((((==>) :bool->bool->bool)
                  (((?) :(num->bool)->bool)
                   (\(d :num).
                    ((((=) :num->num->bool) (n :num))
                     ((((+) :num->num->num) (m :num)) (d :num))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(num->bool)->bool)
                    (\(n' :num).
                     ((((=) :real->real->bool)
                       (((real_add :real->real->real)
                         ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                        ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                      ((real_of_num :num->real) (n' :num))))))
                  (((?) :(num->bool)->bool)
                   (\(n' :num).
                    ((((=) :real->real->bool)
                      (((real_add :real->real->real)
                        ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                       ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                     ((real_neg :real->real) ((real_of_num :num->real) (n' :num)))))))) [sufficient13]
                proof
                  now [sufficient14]
                    let d be num;
                    thus ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(n' :num).
                        ((((=) :real->real->bool)
                          (((real_add :real->real->real)
                            ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                           ((real_neg :real->real)
                            ((real_of_num :num->real)
                             ((((+) :num->num->num) (m :num)) (d :num))))))
                         ((real_of_num :num->real) (n' :num))))))
                     (((?) :(num->bool)->bool)
                      (\(n' :num).
                       ((((=) :real->real->bool)
                         (((real_add :real->real->real)
                           ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                          ((real_neg :real->real)
                           ((real_of_num :num->real)
                            ((((+) :num->num->num) (m :num)) (d :num))))))
                        ((real_neg :real->real) ((real_of_num :num->real) (n' :num)))))))
                    proof
                      (((?) :(num->bool)->bool)
                       (\(n' :num).
                        ((((\/) :bool->bool->bool)
                          ((((=) :real->real->bool)
                            (((real_add :real->real->real)
                              ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                             (((real_add :real->real->real)
                               ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                              ((real_neg :real->real) ((real_of_num :num->real) (d :num))))))
                           ((real_of_num :num->real) (n' :num))))
                         ((((=) :real->real->bool)
                           (((real_add :real->real->real)
                             ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                            (((real_add :real->real->real)
                              ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                             ((real_neg :real->real) ((real_of_num :num->real) (d :num))))))
                          ((real_neg :real->real) ((real_of_num :num->real) (n' :num))))))) [sufficient15] by REWRITE_TAC
                        [EXISTS_OR_THM;
                        GSYM REAL_NEG_ADD;
                        REAL_EQ_NEG2;
                        REAL_OF_NUM_ADD;
                        REAL_OF_NUM_EQ;
                        GSYM EXISTS_REFL];
                    qed by REWRITE_TAC [GSYM REAL_OF_NUM_ADD; OR_EXISTS_THM; REAL_NEG_ADD], sufficient15;
                  end;
                qed by DISCH_THEN (X_CHOOSE_THEN `d:num` SUBST1_TAC), hyp4, hyp6, sufficient14;
              qed by REWRITE_TAC [LE_EXISTS], sufficient13;
              ((((==>) :bool->bool->bool)
                ((((<=) :num->num->bool) (n :num)) (m :num)))
               ((((\/) :bool->bool->bool)
                 (((?) :(num->bool)->bool)
                  (\(n' :num).
                   ((((=) :real->real->bool)
                     (((real_add :real->real->real)
                       ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                      ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                    ((real_of_num :num->real) (n' :num))))))
                (((?) :(num->bool)->bool)
                 (\(n' :num).
                  ((((=) :real->real->bool)
                    (((real_add :real->real->real)
                      ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                     ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                   ((real_neg :real->real) ((real_of_num :num->real) (n' :num)))))))) [second6]
              proof
                ((((==>) :bool->bool->bool)
                  (((?) :(num->bool)->bool)
                   (\(d :num).
                    ((((=) :num->num->bool) (m :num))
                     ((((+) :num->num->num) (n :num)) (d :num))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(num->bool)->bool)
                    (\(n' :num).
                     ((((=) :real->real->bool)
                       (((real_add :real->real->real)
                         ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                        ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                      ((real_of_num :num->real) (n' :num))))))
                  (((?) :(num->bool)->bool)
                   (\(n' :num).
                    ((((=) :real->real->bool)
                      (((real_add :real->real->real)
                        ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                       ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                     ((real_neg :real->real) ((real_of_num :num->real) (n' :num)))))))) [sufficient16]
                proof
                  now [sufficient17]
                    let d be num;
                    thus ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(n' :num).
                        ((((=) :real->real->bool)
                          (((real_add :real->real->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((((+) :num->num->num) (n :num)) (d :num)))))
                           ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                         ((real_of_num :num->real) (n' :num))))))
                     (((?) :(num->bool)->bool)
                      (\(n' :num).
                       ((((=) :real->real->bool)
                         (((real_add :real->real->real)
                           ((real_neg :real->real)
                            ((real_of_num :num->real)
                             ((((+) :num->num->num) (n :num)) (d :num)))))
                          ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                        ((real_neg :real->real) ((real_of_num :num->real) (n' :num)))))))
                    proof
                      (((?) :(num->bool)->bool)
                       (\(n' :num).
                        ((((\/) :bool->bool->bool)
                          ((((=) :real->real->bool)
                            (((real_add :real->real->real)
                              (((real_add :real->real->real)
                                ((real_neg :real->real) ((real_of_num :num->real) (n :num))))
                               ((real_neg :real->real) ((real_of_num :num->real) (d :num)))))
                             ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                           ((real_of_num :num->real) (n' :num))))
                         ((((=) :real->real->bool)
                           (((real_add :real->real->real)
                             (((real_add :real->real->real)
                               ((real_neg :real->real) ((real_of_num :num->real) (n :num))))
                              ((real_neg :real->real) ((real_of_num :num->real) (d :num)))))
                            ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                          ((real_neg :real->real) ((real_of_num :num->real) (n' :num))))))) [sufficient18] by REWRITE_TAC
                        [EXISTS_OR_THM;
                        GSYM REAL_NEG_ADD;
                        REAL_EQ_NEG2;
                        REAL_OF_NUM_ADD;
                        REAL_OF_NUM_EQ;
                        GSYM EXISTS_REFL];
                    qed by REWRITE_TAC [GSYM REAL_OF_NUM_ADD; OR_EXISTS_THM; REAL_NEG_ADD], sufficient18;
                  end;
                qed by DISCH_THEN (X_CHOOSE_THEN `d:num` SUBST1_TAC), hyp4, hyp6, sufficient17;
              qed by REWRITE_TAC [LE_EXISTS], sufficient16;
            qed by DISJ_CASES_THEN MP_TAC
              (SPECL [`m:num`; `n:num`] LE_CASES), hyp4, hyp6, first6, second6;
          qed by ASM_REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; EXISTS_OR_THM], hyp4, hyp6, sufficient12;
        end;
      qed by X_CHOOSE_THEN `n:num` DISJ_CASES_TAC
        (SPEC `y:int` dest_int_rep), hyp4, first4, second5;
    end;
  qed by X_CHOOSE_THEN `m:num` DISJ_CASES_TAC
    (SPEC `x:int` dest_int_rep), first, second3;
qed by REWRITE_TAC [int_add; GSYM int_rep; is_int], sufficient;
|miz}));;

let int_sub = new_definition
  `x - y = int_of_real(real_of_int x - real_of_int y)`;;

let int_sub_th = Miz3_inline.prove
 (`!x y. real_of_int(x - y) = (real_of_int x) - (real_of_int y)`,
  ("@binding:int.ml:126:4:int_sub_th:0", {miz|forall x y. real_of_int (x - y) = real_of_int x - real_of_int y by REWRITE_TAC [int_sub; real_sub; GSYM int_neg_th; GSYM int_add_th; int_abstr];
|miz}));;

let int_mul = new_definition
  `x * y = int_of_real ((real_of_int x) * (real_of_int y))`;;

let int_mul_th = Miz3_inline.prove
 (`!x y. real_of_int(x * y) = (real_of_int x) * (real_of_int y)`,
  ("@binding:int.ml:134:4:int_mul_th:0", {miz|forall x y. real_of_int (x * y) = real_of_int x * real_of_int y
proof
  let x y be int;
  exists n.
      real_of_int x * real_of_int y = &n \/
      real_of_int x * real_of_int y = -- &n [sufficient]
  proof
    now [first]
      let m be num;
      assume real_of_int x = &m [hyp];
      thus exists n.
          real_of_int x * real_of_int y = &n \/
          real_of_int x * real_of_int y = -- &n
      proof
        now [first2]
          let n be num;
          assume real_of_int y = &n [hyp2];
          thus exists n.
              real_of_int x * real_of_int y = &n \/
              real_of_int x * real_of_int y = -- &n
          proof
            ((((\/) :bool->bool->bool)
              (((?) :(num->bool)->bool)
               (\(n' :num).
                ((((=) :real->real->bool)
                  (((real_mul :real->real->real)
                    ((real_of_num :num->real) (m :num)))
                   ((real_of_num :num->real) (n :num))))
                 ((real_of_num :num->real) (n' :num))))))
             (((?) :(num->bool)->bool)
              (\(n' :num).
               ((((=) :real->real->bool)
                 (((real_mul :real->real->real)
                   ((real_of_num :num->real) (m :num)))
                  ((real_of_num :num->real) (n :num))))
                ((real_neg :real->real) ((real_of_num :num->real) (n' :num))))))) [sufficient2] by REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG; REAL_OF_NUM_MUL; REAL_EQ_NEG2; REAL_OF_NUM_EQ; GSYM EXISTS_REFL];
          qed by ASM_REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; EXISTS_OR_THM], hyp, hyp2, sufficient2;
        end;
        now [second]
          let n be num;
          assume real_of_int y = -- &n [hyp3];
          thus exists n.
              real_of_int x * real_of_int y = &n \/
              real_of_int x * real_of_int y = -- &n
          proof
            ((((\/) :bool->bool->bool)
              (((?) :(num->bool)->bool)
               (\(n' :num).
                ((((=) :real->real->bool)
                  (((real_mul :real->real->real)
                    ((real_of_num :num->real) (m :num)))
                   ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                 ((real_of_num :num->real) (n' :num))))))
             (((?) :(num->bool)->bool)
              (\(n' :num).
               ((((=) :real->real->bool)
                 (((real_mul :real->real->real)
                   ((real_of_num :num->real) (m :num)))
                  ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                ((real_neg :real->real) ((real_of_num :num->real) (n' :num))))))) [sufficient3] by REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG; REAL_OF_NUM_MUL; REAL_EQ_NEG2; REAL_OF_NUM_EQ; GSYM EXISTS_REFL];
          qed by ASM_REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; EXISTS_OR_THM], hyp, hyp3, sufficient3;
        end;
      qed by X_CHOOSE_THEN `n:num` DISJ_CASES_TAC
        (SPEC `y:int` dest_int_rep), hyp, first2, second;
    end;
    now [second2]
      let m be num;
      assume real_of_int x = -- &m [hyp4];
      thus exists n.
          real_of_int x * real_of_int y = &n \/
          real_of_int x * real_of_int y = -- &n
      proof
        now [first3]
          let n be num;
          assume real_of_int y = &n [hyp5];
          thus exists n.
              real_of_int x * real_of_int y = &n \/
              real_of_int x * real_of_int y = -- &n
          proof
            ((((\/) :bool->bool->bool)
              (((?) :(num->bool)->bool)
               (\(n' :num).
                ((((=) :real->real->bool)
                  (((real_mul :real->real->real)
                    ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                   ((real_of_num :num->real) (n :num))))
                 ((real_of_num :num->real) (n' :num))))))
             (((?) :(num->bool)->bool)
              (\(n' :num).
               ((((=) :real->real->bool)
                 (((real_mul :real->real->real)
                   ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                  ((real_of_num :num->real) (n :num))))
                ((real_neg :real->real) ((real_of_num :num->real) (n' :num))))))) [sufficient4] by REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG; REAL_OF_NUM_MUL; REAL_EQ_NEG2; REAL_OF_NUM_EQ; GSYM EXISTS_REFL];
          qed by ASM_REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; EXISTS_OR_THM], hyp4, hyp5, sufficient4;
        end;
        now [second3]
          let n be num;
          assume real_of_int y = -- &n [hyp6];
          thus exists n.
              real_of_int x * real_of_int y = &n \/
              real_of_int x * real_of_int y = -- &n
          proof
            ((((\/) :bool->bool->bool)
              (((?) :(num->bool)->bool)
               (\(n' :num).
                ((((=) :real->real->bool)
                  (((real_mul :real->real->real)
                    ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                   ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                 ((real_of_num :num->real) (n' :num))))))
             (((?) :(num->bool)->bool)
              (\(n' :num).
               ((((=) :real->real->bool)
                 (((real_mul :real->real->real)
                   ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                  ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
                ((real_neg :real->real) ((real_of_num :num->real) (n' :num))))))) [sufficient5] by REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG; REAL_OF_NUM_MUL; REAL_EQ_NEG2; REAL_OF_NUM_EQ; GSYM EXISTS_REFL];
          qed by ASM_REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; EXISTS_OR_THM], hyp4, hyp6, sufficient5;
        end;
      qed by X_CHOOSE_THEN `n:num` DISJ_CASES_TAC
        (SPEC `y:int` dest_int_rep), hyp4, first3, second3;
    end;
  qed by X_CHOOSE_THEN `m:num` DISJ_CASES_TAC
    (SPEC `x:int` dest_int_rep), first, second2;
qed by REWRITE_TAC [int_mul; GSYM int_rep; is_int], sufficient;
|miz}));;

let int_abs = new_definition
  `abs x = int_of_real(abs(real_of_int x))`;;

let int_abs_th = Miz3_inline.prove
 (`!x. real_of_int(abs x) = abs(real_of_int x)`,
  ("@binding:int.ml:146:4:int_abs_th:0", {miz|forall x. real_of_int (abs x) = abs (real_of_int x)
proof
  let x be int;
  real_of_int
  (int_of_real
  (if &0 <= real_of_int x then real_of_int x else --real_of_int x)) =
  (if &0 <= real_of_int x then real_of_int x else --real_of_int x) [sufficient]
  proof
    cases;
    suppose &0 <= real_of_int x [case_hyp];
    qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [GSYM int_neg; int_neg_th; int_abstr]), case_hyp;
    suppose ~(&0 <= real_of_int x) [case_hyp2];
    qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [GSYM int_neg; int_neg_th; int_abstr]), case_hyp2;
  end;
qed by REWRITE_TAC [int_abs; real_abs], sufficient;
|miz}));;

let int_sgn = new_definition
  `int_sgn x = int_of_real(real_sgn(real_of_int x))`;;

let int_sgn_th = Miz3_inline.prove
 (`!x. real_of_int(int_sgn x) = real_sgn(real_of_int x)`,
  ("@binding:int.ml:154:4:int_sgn_th:0", {miz|forall x. real_of_int (int_sgn x) = real_sgn (real_of_int x)
proof
  let x be int;
  integer
  (if &0 < real_of_int x
   then &1
   else if real_of_int x < &0 then -- &1 else &0) [sufficient]
  proof
    now [branch]
      assume &0 < real_of_int x [hyp];
      thus integer (&1) by MESON_TAC [is_int], hyp;
    end;
    now [branch2]
      assume ~(&0 < real_of_int x) [hyp2];
      assume real_of_int x < &0 [hyp3];
      thus integer (-- &1) by MESON_TAC [is_int], hyp2, hyp3;
    end;
    now [branch3]
      assume ~(&0 < real_of_int x) [hyp4];
      assume ~(real_of_int x < &0) [hyp5];
      thus integer (&0) by MESON_TAC [is_int], hyp4, hyp5;
    end;
  qed by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [])), branch, branch2, branch3;
qed by REWRITE_TAC [int_sgn; real_sgn; GSYM int_rep], sufficient;
|miz}));;

let int_max = new_definition
  `int_max x y = int_of_real(max (real_of_int x) (real_of_int y))`;;

let int_max_th = Miz3_inline.prove
 (`!x y. real_of_int(max x y) = max (real_of_int x) (real_of_int y)`,
  ("@binding:int.ml:163:4:int_max_th:0", {miz|forall x y. real_of_int (max x y) = max (real_of_int x) (real_of_int y)
proof
  let x y be int;
  real_of_int
  (int_of_real
  (if real_of_int x <= real_of_int y
   then real_of_int y
   else real_of_int x)) =
  (if real_of_int x <= real_of_int y
   then real_of_int y
   else real_of_int x) [sufficient]
  proof
    cases;
    suppose real_of_int x <= real_of_int y [case_hyp];
    qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [int_abstr]), case_hyp;
    suppose ~(real_of_int x <= real_of_int y) [case_hyp2];
    qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [int_abstr]), case_hyp2;
  end;
qed by REWRITE_TAC [int_max; real_max], sufficient;
|miz}));;

let int_min = new_definition
  `int_min x y = int_of_real(min (real_of_int x) (real_of_int y))`;;

let int_min_th = Miz3_inline.prove
 (`!x y. real_of_int(min x y) = min (real_of_int x) (real_of_int y)`,
  ("@binding:int.ml:171:4:int_min_th:0", {miz|forall x y. real_of_int (min x y) = min (real_of_int x) (real_of_int y)
proof
  let x y be int;
  real_of_int
  (int_of_real
  (if real_of_int x <= real_of_int y
   then real_of_int x
   else real_of_int y)) =
  (if real_of_int x <= real_of_int y
   then real_of_int x
   else real_of_int y) [sufficient]
  proof
    cases;
    suppose real_of_int x <= real_of_int y [case_hyp];
    qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [int_abstr]), case_hyp;
    suppose ~(real_of_int x <= real_of_int y) [case_hyp2];
    qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [int_abstr]), case_hyp2;
  end;
qed by REWRITE_TAC [int_min; real_min], sufficient;
|miz}));;

let int_pow = new_definition
  `x pow n = int_of_real((real_of_int x) pow n)`;;

let int_pow_th = Miz3_inline.prove
 (`!x n. real_of_int(x pow n) = (real_of_int x) pow n`,
  ("@binding:int.ml:179:4:int_pow_th:0", {miz|!(x:int) (n:num).
    (real_of_int:int->real) ((int_pow:int->num->int) (x:int) (n:num)) =
    (real_pow:real->num->real) ((real_of_int:int->real) (x:int))
    (n:num) [1]
proof
  let x be int;
  (real_of_int:int->real)
  ((int_of_real:real->int) ((real_of_num:num->real)1)) =
  (real_of_num:num->real)1 [2]
    by REWRITE_TAC [GSYM int_of_num; int_of_num_th];
  (real_of_int:int->real)
  ((int_of_real:real->int)
  ((real_pow:real->num->real) ((real_of_int:int->real) (x:int)) 0)) =
  (real_pow:real->num->real) ((real_of_int:int->real) (x:int)) 0 [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_pow]),2;
  !(n:num).
      (real_of_int:int->real)
      ((int_of_real:real->int)
      ((real_pow:real->num->real) ((real_of_int:int->real) (x:int))
      (n:num))) =
      (real_pow:real->num->real) ((real_of_int:int->real) (x:int))
      (n:num)
      ==> (real_of_int:int->real)
          ((int_of_real:real->int)
          ((real_pow:real->num->real) ((real_of_int:int->real) (x:int))
          ((SUC:num->num) (n:num)))) =
          (real_pow:real->num->real) ((real_of_int:int->real) (x:int))
          ((SUC:num->num) (n:num)) [4]
  proof
    let n be num;
    assume (real_of_int:int->real)
           ((int_of_real:real->int)
           ((real_pow:real->num->real)
            ((real_of_int:int->real) (x:int))
           (n:num))) =
           (real_pow:real->num->real) ((real_of_int:int->real) (x:int))
           (n:num) [5];
    (real_of_int:int->real)
    ((int_of_real:real->int)
    ((real_mul:real->real->real) ((real_of_int:int->real) (x:int))
    ((real_of_int:int->real)
    ((int_of_real:real->int)
    ((real_pow:real->num->real) ((real_of_int:int->real) (x:int))
    (n:num)))))) =
    (real_mul:real->real->real) ((real_of_int:int->real) (x:int))
    ((real_of_int:int->real)
    ((int_of_real:real->int)
    ((real_pow:real->num->real) ((real_of_int:int->real) (x:int))
    (n:num)))) [6] from ASM_REWRITE_TAC [GSYM int_mul; int_mul_th];
    (real_of_int:int->real)
    ((int_of_real:real->int)
    ((real_mul:real->real->real) ((real_of_int:int->real) (x:int))
    ((real_pow:real->num->real) ((real_of_int:int->real) (x:int))
    (n:num)))) =
    (real_mul:real->real->real) ((real_of_int:int->real) (x:int))
    ((real_pow:real->num->real) ((real_of_int:int->real) (x:int))
    (n:num)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) SUBST1_TAC SYM)),5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_pow]),5,7;
  !(n:num).
      (real_of_int:int->real)
      ((int_of_real:real->int)
      ((real_pow:real->num->real) ((real_of_int:int->real) (x:int))
      (n:num))) =
      (real_pow:real->num->real) ((real_of_int:int->real) (x:int))
      (n:num) [8] by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_pow]),8;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* All collected into a single rewrite                                       *)
(* ------------------------------------------------------------------------- *)

let REAL_OF_INT_CLAUSES = Miz3_inline.prove
 (`(!x y. real_of_int x = real_of_int y <=> x = y) /\
   (!x y. real_of_int x >= real_of_int y <=> x >= y) /\
   (!x y. real_of_int x > real_of_int y <=> x > y) /\
   (!x y. real_of_int x <= real_of_int y <=> x <= y) /\
   (!x y. real_of_int x < real_of_int y <=> x < y) /\
   (!x y. max (real_of_int x) (real_of_int y) = real_of_int(max x y)) /\
   (!x y. min (real_of_int x) (real_of_int y) = real_of_int(min x y)) /\
   (!n. &n = real_of_int(&n)) /\
   (!x. --real_of_int x = real_of_int(--x)) /\
   (!x. abs(real_of_int x) = real_of_int(abs x)) /\
   (!x y. max (real_of_int x) (real_of_int y) = real_of_int(max x y)) /\
   (!x y. min (real_of_int x) (real_of_int y) = real_of_int(min x y)) /\
   (!x. real_sgn (real_of_int x) = real_of_int(int_sgn x)) /\
   (!x y. real_of_int x + real_of_int y = real_of_int(x + y)) /\
   (!x y. real_of_int x - real_of_int y = real_of_int(x - y)) /\
   (!x y. real_of_int x * real_of_int y = real_of_int(x * y)) /\
   (!x n. real_of_int x pow n = real_of_int(x pow n))`,
  ("@binding:int.ml:191:4:REAL_OF_INT_CLAUSES:0", {miz|(forall x y. real_of_int x = real_of_int y <=> x = y) /\
(forall x y. real_of_int x >= real_of_int y <=> x >= y) /\
(forall x y. real_of_int x > real_of_int y <=> x > y) /\
(forall x y. real_of_int x <= real_of_int y <=> x <= y) /\
(forall x y. real_of_int x < real_of_int y <=> x < y) /\
(forall x y.
     max (real_of_int x) (real_of_int y) = real_of_int (max x y)) /\
(forall x y.
     min (real_of_int x) (real_of_int y) = real_of_int (min x y)) /\
(forall n. &n = real_of_int (&n)) /\
(forall x. --real_of_int x = real_of_int (--x)) /\
(forall x. abs (real_of_int x) = real_of_int (abs x)) /\
(forall x y.
     max (real_of_int x) (real_of_int y) = real_of_int (max x y)) /\
(forall x y.
     min (real_of_int x) (real_of_int y) = real_of_int (min x y)) /\
(forall x. real_sgn (real_of_int x) = real_of_int (int_sgn x)) /\
(forall x y. real_of_int x + real_of_int y = real_of_int (x + y)) /\
(forall x y. real_of_int x - real_of_int y = real_of_int (x - y)) /\
(forall x y. real_of_int x * real_of_int y = real_of_int (x * y)) /\
(forall x n. real_of_int x pow n = real_of_int (x pow n)) by REWRITE_TAC
  [int_eq;
  int_ge;
  int_gt;
  int_le;
  int_lt;
  int_max_th;
  int_min_th;
  int_of_num_th;
  int_neg_th;
  int_abs_th;
  int_max_th;
  int_min_th;
  int_sgn_th;
  int_add_th;
  int_sub_th;
  int_mul_th;
  int_pow_th];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A few convenient theorems about the integer type.                         *)
(* ------------------------------------------------------------------------- *)

let INT_IMAGE = Miz3_inline.prove
 (`!x. (?n. x = &n) \/ (?n. x = --(&n))`,
  ("@binding:int.ml:217:4:INT_IMAGE:0", {miz|!(x:int). ((exists n. x = &n) \/ (exists n. x = -- &n))
proof
  let x be int;
  now [first]
    let n be num;
    assume real_of_int x = &n [hyp];
    thus (exists n. x = &n) \/ (exists n. x = -- &n)
    proof
      int_of_real (real_of_int x) = int_of_real (&n) [fact] by AP_TERM `int_of_real`, hyp;
      int_of_real (real_of_int x) = int_of_real (&n)
      ==> (exists n. x = &n) \/ (exists n. x = -- &n) [sufficient]
      proof
        x = int_of_real (&n) ==> (exists n. x = &n) \/ (exists n. x = -- &n) [sufficient2]
        proof
          (exists n'. int_of_real (&n) = &n') \/
          (exists n'. int_of_real (&n) = -- &n') [sufficient3]
          proof
            (exists n'. int_of_real (&n) = int_of_real (&n')) \/
            (exists n'.
                 int_of_real (&n) = int_of_real (--real_of_int (int_of_real (&n')))) [sufficient4]
            proof
              exists n'. int_of_real (&n) = int_of_real (&n') [sufficient5]
              proof
                take n;
              qed by REWRITE_TAC [int_abstr];
            qed by DISJ1_TAC, sufficient5;
          qed by REWRITE_TAC [int_of_num; int_neg], sufficient4;
        qed by DISCH_THEN SUBST1_TAC, sufficient3;
      qed by REWRITE_TAC [int_abstr], sufficient2;
    qed by MATCH_MP_TAC, sufficient, fact;
  end;
  now [second]
    let n be num;
    assume real_of_int x = -- &n [hyp2];
    thus (exists n. x = &n) \/ (exists n. x = -- &n)
    proof
      int_of_real (real_of_int x) = int_of_real (-- &n) [fact2] by AP_TERM `int_of_real`, hyp2;
      int_of_real (real_of_int x) = int_of_real (-- &n)
      ==> (exists n. x = &n) \/ (exists n. x = -- &n) [sufficient6]
      proof
        x = int_of_real (-- &n) ==> (exists n. x = &n) \/ (exists n. x = -- &n) [sufficient7]
        proof
          (exists n'. int_of_real (-- &n) = &n') \/
          (exists n'. int_of_real (-- &n) = -- &n') [sufficient8]
          proof
            (exists n'. int_of_real (-- &n) = int_of_real (&n')) \/
            (exists n'.
                 int_of_real (-- &n) =
                 int_of_real (--real_of_int (int_of_real (&n')))) [sufficient9]
            proof
              exists n'.
                  int_of_real (-- &n) =
                  int_of_real (--real_of_int (int_of_real (&n'))) [sufficient10]
              proof
                take n;
              qed by REWRITE_TAC [GSYM int_of_num; int_of_num_th];
            qed by DISJ2_TAC, sufficient10;
          qed by REWRITE_TAC [int_of_num; int_neg], sufficient9;
        qed by DISCH_THEN SUBST1_TAC, sufficient8;
      qed by REWRITE_TAC [int_abstr], sufficient7;
    qed by MATCH_MP_TAC, sufficient6, fact2;
  end;
qed by X_CHOOSE_THEN `n:num` DISJ_CASES_TAC
  (SPEC `x:int` dest_int_rep), first, second;
|miz}));;

let FORALL_INT_CASES = Miz3_inline.prove
 (`!P:int->bool. (!x. P x) <=> (!n. P(&n)) /\ (!n. P(-- &n))`,
  ("@binding:int.ml:227:4:FORALL_INT_CASES:0", {miz|!(P:int->bool). ((forall x. P x) <=> (forall n. P (&n)) /\ (forall n. P (-- &n))) by MESON_TAC [INT_IMAGE];
|miz}));;

let EXISTS_INT_CASES = Miz3_inline.prove
 (`!P:int->bool. (?x. P x) <=> (?n. P(&n)) \/ (?n. P(-- &n))`,
  ("@binding:int.ml:231:4:EXISTS_INT_CASES:0", {miz|!(P:int->bool). ((exists x. P x) <=> (exists n. P (&n)) \/ (exists n. P (-- &n))) by MESON_TAC [INT_IMAGE];
|miz}));;

let INT_LT_DISCRETE = Miz3_inline.prove
 (`!x y. x < y <=> (x + &1) <= y`,
  ("@binding:int.ml:235:4:INT_LT_DISCRETE:0", {miz|!(x:int) y. (x < y <=> x + &1 <= y)
proof
  let x y be int;
  real_of_int x < real_of_int y <=>
  real_of_int x + real_of_int (&1) <= real_of_int y [sufficient]
  proof
    now [first]
      let m be num;
      thus real_of_int (&m) < real_of_int y <=>
      real_of_int (&m) + real_of_int (&1) <= real_of_int y
      proof
        now [first2]
          let n be num;
          thus real_of_int (&m) < real_of_int (&n) <=>
          real_of_int (&m) + real_of_int (&1) <= real_of_int (&n)
          proof
            m < n <=> SUC m <= n [sufficient5] by REWRITE_TAC [ADD_CLAUSES; LE_SUC_LT; LT_SUC_LE];
            m < n <=> 1 + m <= n [sufficient4] by REWRITE_TAC [GSYM ADD1; ONCE_REWRITE_RULE [ADD_SYM] (GSYM ADD1)], sufficient5;
            ((((=) :bool->bool->bool)
              (((real_lt :real->real->bool) ((real_of_num :num->real) (m :num)))
               ((real_of_num :num->real) (n :num))))
             (((real_le :real->real->bool)
               (((real_add :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                ((real_of_num :num->real) (m :num))))
              ((real_of_num :num->real) (n :num)))) [sufficient3] by REWRITE_TAC [REAL_OF_NUM_LE; REAL_OF_NUM_LT; REAL_OF_NUM_ADD], sufficient4;
            ((((=) :bool->bool->bool)
              (((real_lt :real->real->bool) ((real_of_num :num->real) (m :num)))
               ((real_of_num :num->real) (n :num))))
             (((real_le :real->real->bool)
               (((real_add :real->real->real) ((real_of_num :num->real) (m :num)))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((real_of_num :num->real) (n :num)))) [sufficient2] by ONCE_REWRITE_TAC [REAL_ADD_SYM], sufficient3;
          qed by REWRITE_TAC [int_neg_th; int_of_num_th], sufficient2;
        end;
        now [second]
          let n be num;
          thus real_of_int (&m) < real_of_int (-- &n) <=>
          real_of_int (&m) + real_of_int (&1) <= real_of_int (-- &n)
          proof
            n + m < 0 <=> SUC n + m <= 0 [sufficient11] by REWRITE_TAC [ADD_CLAUSES; LE_SUC_LT; LT_SUC_LE];
            n + m < 0 <=> (1 + n) + m <= 0 [sufficient10] by REWRITE_TAC [GSYM ADD1; ONCE_REWRITE_RULE [ADD_SYM] (GSYM ADD1)], sufficient11;
            &n + &m < (&0 :real) <=> (&1 + &n) + &m <= (&0 :real) [sufficient9] by REWRITE_TAC [REAL_OF_NUM_LE; REAL_OF_NUM_LT; REAL_OF_NUM_ADD], sufficient10;
            &m + &n < (&0 :real) <=> &m + &1 + &n <= (&0 :real) [sufficient8] by ONCE_REWRITE_TAC [REAL_ADD_SYM], sufficient9;
            &m + &n < (&0 :real) <=> (&m + &1) + &n <= (&0 :real) [sufficient7] by REWRITE_TAC [GSYM REAL_ADD_ASSOC], sufficient8;
            ((((=) :bool->bool->bool)
              (((real_lt :real->real->bool) ((real_of_num :num->real) (m :num)))
               ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
             (((real_le :real->real->bool)
               (((real_add :real->real->real) ((real_of_num :num->real) (m :num)))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((real_neg :real->real) ((real_of_num :num->real) (n :num))))) [sufficient6] by REWRITE_TAC [REAL_LE_LNEG; REAL_LT_LNEG; REAL_LE_RNEG; REAL_LT_RNEG], sufficient7;
          qed by REWRITE_TAC [int_neg_th; int_of_num_th], sufficient6;
        end;
      qed by DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC)
        (SPEC `y:int` INT_IMAGE), first2, second;
    end;
    now [second2]
      let m be num;
      thus real_of_int (-- &m) < real_of_int y <=>
      real_of_int (-- &m) + real_of_int (&1) <= real_of_int y
      proof
        now [first3]
          let n be num;
          thus real_of_int (-- &m) < real_of_int (&n) <=>
          real_of_int (-- &m) + real_of_int (&1) <= real_of_int (&n)
          proof
            0 < n + m <=> 1 <= n + m [sufficient16] by REWRITE_TAC [SYM (REWRITE_CONV [ARITH_SUC] `SUC 0`); ADD_CLAUSES; LE_SUC_LT; LT_SUC_LE];
            (&0 :real) < &n + &m <=> (&1 :real) <= &n + &m [sufficient15] by REWRITE_TAC [REAL_OF_NUM_LE; REAL_OF_NUM_LT; REAL_OF_NUM_ADD], sufficient16;
            (&0 :real) < &n + &m <=> (&1 :real) + -- &m <= &n [sufficient14] by REWRITE_TAC [GSYM real_sub; REAL_LE_SUB_RADD], sufficient15;
            (&0 :real) < &m + &n <=> -- &m + (&1 :real) <= &n [sufficient13] by ONCE_REWRITE_TAC [REAL_ADD_SYM], sufficient14;
            ((((=) :bool->bool->bool)
              (((real_lt :real->real->bool)
                ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
               ((real_of_num :num->real) (n :num))))
             (((real_le :real->real->bool)
               (((real_add :real->real->real)
                 ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((real_of_num :num->real) (n :num)))) [sufficient12] by REWRITE_TAC [REAL_LE_LNEG; REAL_LT_LNEG; REAL_LE_RNEG; REAL_LT_RNEG], sufficient13;
          qed by REWRITE_TAC [int_neg_th; int_of_num_th], sufficient12;
        end;
        now [second3]
          let n be num;
          thus real_of_int (-- &m) < real_of_int (-- &n) <=>
          real_of_int (-- &m) + real_of_int (&1) <= real_of_int (-- &n)
          proof
            n < m <=> SUC n <= 0 + m [sufficient24] by REWRITE_TAC [ADD_CLAUSES; LE_SUC_LT; LT_SUC_LE];
            n < m <=> 1 + n <= 0 + m [sufficient23] by REWRITE_TAC [GSYM ADD1; ONCE_REWRITE_RULE [ADD_SYM] (GSYM ADD1)], sufficient24;
            ((((=) :bool->bool->bool)
              (((real_lt :real->real->bool) ((real_of_num :num->real) (n :num)))
               ((real_of_num :num->real) (m :num))))
             (((real_le :real->real->bool)
               (((real_add :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                ((real_of_num :num->real) (n :num))))
              (((real_add :real->real->real)
                ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
               ((real_of_num :num->real) (m :num))))) [sufficient22] by REWRITE_TAC [REAL_OF_NUM_LE; REAL_OF_NUM_LT; REAL_OF_NUM_ADD], sufficient23;
            ((((=) :bool->bool->bool)
              (((real_lt :real->real->bool) ((real_of_num :num->real) (n :num)))
               ((real_of_num :num->real) (m :num))))
             (((real_le :real->real->bool)
               (((real_add :real->real->real)
                 (((real_add :real->real->real)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((real_of_num :num->real) (n :num))))
                ((real_neg :real->real) ((real_of_num :num->real) (m :num)))))
              ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))) [sufficient21] by REWRITE_TAC [GSYM real_sub; REAL_LE_SUB_RADD], sufficient22;
            ((((=) :bool->bool->bool)
              (((real_lt :real->real->bool) ((real_of_num :num->real) (n :num)))
               ((real_of_num :num->real) (m :num))))
             (((real_le :real->real->bool)
               (((real_add :real->real->real)
                 ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                (((real_add :real->real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 ((real_of_num :num->real) (n :num)))))
              ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))) [sufficient20] by ONCE_REWRITE_TAC [REAL_ADD_SYM], sufficient21;
            ((((=) :bool->bool->bool)
              (((real_lt :real->real->bool) ((real_of_num :num->real) (n :num)))
               ((real_of_num :num->real) (m :num))))
             (((real_le :real->real->bool)
               (((real_add :real->real->real)
                 (((real_add :real->real->real)
                   ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((real_of_num :num->real) (n :num))))
              ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))) [sufficient19] by REWRITE_TAC [GSYM REAL_ADD_ASSOC], sufficient20;
            ((((=) :bool->bool->bool)
              (((real_lt :real->real->bool) ((real_of_num :num->real) (n :num)))
               ((real_of_num :num->real) (m :num))))
             (((real_le :real->real->bool)
               (((real_add :real->real->real)
                 ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((real_neg :real->real) ((real_of_num :num->real) (n :num))))) [sufficient18] by REWRITE_TAC [REAL_LE_LNEG; REAL_LT_LNEG; REAL_LE_RNEG; REAL_LT_RNEG], sufficient19;
            ((((=) :bool->bool->bool)
              (((real_lt :real->real->bool)
                ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
               ((real_neg :real->real) ((real_of_num :num->real) (n :num)))))
             (((real_le :real->real->bool)
               (((real_add :real->real->real)
                 ((real_neg :real->real) ((real_of_num :num->real) (m :num))))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((real_neg :real->real) ((real_of_num :num->real) (n :num))))) [sufficient17] by REWRITE_TAC [REAL_LE_NEG2; REAL_LT_NEG2], sufficient18;
          qed by REWRITE_TAC [int_neg_th; int_of_num_th], sufficient17;
        end;
      qed by DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC)
        (SPEC `y:int` INT_IMAGE), first3, second3;
    end;
  qed by DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
    (SPEC `x:int` INT_IMAGE), first, second2;
qed by REWRITE_TAC [int_le; int_lt; int_add_th], sufficient;
|miz}));;

let INT_GT_DISCRETE = Miz3_inline.prove
 (`!x y. x > y <=> x >= (y + &1)`,
  ("@binding:int.ml:254:4:INT_GT_DISCRETE:0", {miz|!(x:int) y. (x > y <=> x >= y + &1) by (REWRITE_TAC [int_gt; int_ge; real_ge; real_gt; GSYM int_le; GSYM int_lt] THEN MATCH_ACCEPT_TAC INT_LT_DISCRETE);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Conversions of integer constants to and from OCaml numbers.               *)
(* ------------------------------------------------------------------------- *)

let is_intconst tm =
  match tm with
    Comb(Const("int_of_num",_),n) -> is_numeral n
  | Comb(Const("int_neg",_),Comb(Const("int_of_num",_),n)) ->
      is_numeral n && not(dest_numeral n =/ num_0)
  | _ -> false;;

let dest_intconst tm =
  match tm with
    Comb(Const("int_of_num",_),n) -> dest_numeral n
  | Comb(Const("int_neg",_),Comb(Const("int_of_num",_),n)) ->
        let nn = dest_numeral n in
        if nn <>/ num_0 then minus_num(dest_numeral n)
        else failwith "dest_intconst"
  | _ -> failwith "dest_intconst";;

let mk_intconst =
  let cast_tm = `int_of_num` and neg_tm = `int_neg` in
  let mk_numconst n = mk_comb(cast_tm,mk_numeral n) in
  fun x -> if x </ num_0 then mk_comb(neg_tm,mk_numconst(minus_num x))
           else mk_numconst x;;

(* ------------------------------------------------------------------------- *)
(* A simple procedure to lift most universal real theorems to integers.      *)
(* For a more complete procedure, give required term to INT_ARITH (below).   *)
(* ------------------------------------------------------------------------- *)

let INT_OF_REAL_THM =
  let dest = `real_of_int`
  and real_ty = `:real`
  and int_ty = `:int`
  and cond_th = Miz3_inline.prove
   (`real_of_int(if b then x else y) =
       if b then real_of_int x else real_of_int y`,
    ("@binding:int.ml:294:16:__miz3_local_12823:0", {miz|parameter b be bool;
parameter x y be int;
real_of_int (if b then x else y) =
(if b then real_of_int x else real_of_int y)
proof
  cases;
  suppose b [case_hyp];
  qed by REWRITE_TAC, case_hyp;
  suppose ~b [case_hyp2];
  qed by REWRITE_TAC, case_hyp2;
end;
|miz})) in
  let thlist = map GSYM
   [int_eq; int_le; int_lt; int_ge; int_gt;
    int_of_num_th; int_neg_th; int_add_th; int_mul_th; int_sgn_th;
    int_sub_th; int_abs_th; int_max_th; int_min_th; int_pow_th; cond_th] in
  let REW_RULE = GEN_REWRITE_RULE DEPTH_CONV thlist in
  let int_tm_of_real_var v =
    let s,ty = dest_var v in
    if ty = real_ty then mk_comb(dest,mk_var(s,int_ty)) else v in
  let int_of_real_var v =
    let s,ty = dest_var v in
    if ty = real_ty then mk_var(s,int_ty) else v in
  let INT_OF_REAL_THM1 th =
    let newavs = subtract (frees (concl th)) (freesl (hyp th)) in
    let avs,bod = strip_forall(concl th) in
    let allavs = newavs@avs in
    let avs' = map int_tm_of_real_var allavs in
    let avs'' = map int_of_real_var avs in
    GENL avs'' (REW_RULE(SPECL avs' (GENL newavs th))) in
  let rec INT_OF_REAL_THM th =
    if is_conj(concl th) then CONJ (INT_OF_REAL_THM (CONJUNCT1 th))
                                   (INT_OF_REAL_THM (CONJUNCT2 th))
    else INT_OF_REAL_THM1 th in
  INT_OF_REAL_THM;;

(* ------------------------------------------------------------------------- *)
(* Collect together all the theorems derived automatically.                  *)
(* ------------------------------------------------------------------------- *)

let INT_ABS_0 = (Miz3_inline.theorem "@binding:int.ml:326:4:INT_ABS_0:0" {miz|(int_abs:int->int) ((int_of_num:num->int)0) = (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_0);
|miz});;
let INT_ABS_1 = (Miz3_inline.theorem "@binding:int.ml:327:4:INT_ABS_1:0" {miz|(int_abs:int->int) ((int_of_num:num->int)1) = (int_of_num:num->int)1 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_1);
|miz});;
let INT_ABS_ABS = (Miz3_inline.theorem "@binding:int.ml:328:4:INT_ABS_ABS:0" {miz|!(x:int).
    (int_abs:int->int) ((int_abs:int->int) (x:int)) =
    (int_abs:int->int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_ABS);
|miz});;
let INT_ABS_BETWEEN = (Miz3_inline.theorem "@binding:int.ml:329:4:INT_ABS_BETWEEN:0" {miz|!(x:int) (y:int) (d:int).
    ((int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int) /\
     (int_lt:int->int->bool) ((int_sub:int->int->int) (x:int) (d:int))
     (y:int) /\
     (int_lt:int->int->bool) (y:int)
     ((int_add:int->int->int) (x:int) (d:int))) =
    (int_lt:int->int->bool)
    ((int_abs:int->int) ((int_sub:int->int->int) (y:int) (x:int)))
    (d:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_BETWEEN);
|miz});;
let INT_ABS_BETWEEN1 = (Miz3_inline.theorem "@binding:int.ml:330:4:INT_ABS_BETWEEN1:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (x:int) (z:int) /\
    (int_lt:int->int->bool)
    ((int_abs:int->int) ((int_sub:int->int->int) (y:int) (x:int)))
    ((int_sub:int->int->int) (z:int) (x:int))
    ==> (int_lt:int->int->bool) (y:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_BETWEEN1);
|miz});;
let INT_ABS_BETWEEN2 = (Miz3_inline.theorem "@binding:int.ml:331:4:INT_ABS_BETWEEN2:0" {miz|!(x0:int) (x:int) (y0:int) (y:int).
    (int_lt:int->int->bool) (x0:int) (y0:int) /\
    (int_lt:int->int->bool)
    ((int_mul:int->int->int) ((int_of_num:num->int)2)
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (x0:int))))
    ((int_sub:int->int->int) (y0:int) (x0:int)) /\
    (int_lt:int->int->bool)
    ((int_mul:int->int->int) ((int_of_num:num->int)2)
    ((int_abs:int->int) ((int_sub:int->int->int) (y:int) (y0:int))))
    ((int_sub:int->int->int) (y0:int) (x0:int))
    ==> (int_lt:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_BETWEEN2);
|miz});;
let INT_ABS_BOUND = (Miz3_inline.theorem "@binding:int.ml:332:4:INT_ABS_BOUND:0" {miz|!(x:int) (y:int) (d:int).
    (int_lt:int->int->bool)
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int)))
    (d:int)
    ==> (int_lt:int->int->bool) (y:int)
        ((int_add:int->int->int) (x:int) (d:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_BOUND);
|miz});;
let INT_ABS_BOUNDS = (Miz3_inline.theorem "@binding:int.ml:333:4:INT_ABS_BOUNDS:0" {miz|!(x:int) (k:int).
    (int_le:int->int->bool) ((int_abs:int->int) (x:int)) (k:int) =
    ((int_le:int->int->bool) ((int_neg:int->int) (k:int)) (x:int) /\
     (int_le:int->int->bool) (x:int) (k:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_BOUNDS);
|miz});;
let INT_ABS_CASES = (Miz3_inline.theorem "@binding:int.ml:334:4:INT_ABS_CASES:0" {miz|!(x:int).
    (x:int) = (int_of_num:num->int)0 \/
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_abs:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_CASES);
|miz});;
let INT_ABS_CIRCLE = (Miz3_inline.theorem "@binding:int.ml:335:4:INT_ABS_CIRCLE:0" {miz|!(x:int) (y:int) (h:int).
    (int_lt:int->int->bool) ((int_abs:int->int) (h:int))
    ((int_sub:int->int->int) ((int_abs:int->int) (y:int))
    ((int_abs:int->int) (x:int)))
    ==> (int_lt:int->int->bool)
        ((int_abs:int->int) ((int_add:int->int->int) (x:int) (h:int)))
        ((int_abs:int->int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_CIRCLE);
|miz});;
let INT_ABS_LE = (Miz3_inline.theorem "@binding:int.ml:336:4:INT_ABS_LE:0" {miz|!(x:int). (int_le:int->int->bool) (x:int) ((int_abs:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_LE);
|miz});;
let INT_ABS_MUL = (Miz3_inline.theorem "@binding:int.ml:337:4:INT_ABS_MUL:0" {miz|!(x:int) (y:int).
    (int_abs:int->int) ((int_mul:int->int->int) (x:int) (y:int)) =
    (int_mul:int->int->int) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_MUL);
|miz});;
let INT_ABS_NEG = (Miz3_inline.theorem "@binding:int.ml:338:4:INT_ABS_NEG:0" {miz|!(x:int).
    (int_abs:int->int) ((int_neg:int->int) (x:int)) =
    (int_abs:int->int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_NEG);
|miz});;
let INT_ABS_NUM = (Miz3_inline.theorem "@binding:int.ml:339:4:INT_ABS_NUM:0" {miz|!(n:num).
    (int_abs:int->int) ((int_of_num:num->int)(n:num)) =
    (int_of_num:num->int)(n:num) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_NUM);
|miz});;
let INT_ABS_NZ = (Miz3_inline.theorem "@binding:int.ml:340:4:INT_ABS_NZ:0" {miz|!(x:int).
    ~((x:int) = (int_of_num:num->int)0) =
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_abs:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_NZ);
|miz});;
let INT_ABS_POS = (Miz3_inline.theorem "@binding:int.ml:341:4:INT_ABS_POS:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_abs:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_POS);
|miz});;
let INT_ABS_POW = (Miz3_inline.theorem "@binding:int.ml:342:4:INT_ABS_POW:0" {miz|!(x:int) (n:num).
    (int_abs:int->int) ((int_pow:int->num->int) (x:int) (n:num)) =
    (int_pow:int->num->int) ((int_abs:int->int) (x:int)) (n:num) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_POW);
|miz});;
let INT_ABS_REFL = (Miz3_inline.theorem "@binding:int.ml:343:4:INT_ABS_REFL:0" {miz|!(x:int).
    ((int_abs:int->int) (x:int) = (x:int)) =
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_REFL);
|miz});;
let INT_ABS_SGN = (Miz3_inline.theorem "@binding:int.ml:344:4:INT_ABS_SGN:0" {miz|!(x:int).
    (int_abs:int->int) ((int_sgn:int->int) (x:int)) =
    (int_sgn:int->int) ((int_abs:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_SGN);
|miz});;
let INT_ABS_SIGN = (Miz3_inline.theorem "@binding:int.ml:345:4:INT_ABS_SIGN:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool)
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int)))
    (y:int)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_SIGN);
|miz});;
let INT_ABS_SIGN2 = (Miz3_inline.theorem "@binding:int.ml:346:4:INT_ABS_SIGN2:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool)
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int)))
    ((int_neg:int->int) (y:int))
    ==> (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_SIGN2);
|miz});;
let INT_ABS_STILLNZ = (Miz3_inline.theorem "@binding:int.ml:347:4:INT_ABS_STILLNZ:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool)
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int)))
    ((int_abs:int->int) (y:int))
    ==> ~((x:int) = (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_STILLNZ);
|miz});;
let INT_ABS_SUB = (Miz3_inline.theorem "@binding:int.ml:348:4:INT_ABS_SUB:0" {miz|!(x:int) (y:int).
    (int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int)) =
    (int_abs:int->int) ((int_sub:int->int->int) (y:int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_SUB);
|miz});;
let INT_ABS_SUB_ABS = (Miz3_inline.theorem "@binding:int.ml:349:4:INT_ABS_SUB_ABS:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool)
    ((int_abs:int->int)
    ((int_sub:int->int->int) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) (y:int))))
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_SUB_ABS);
|miz});;
let INT_ABS_TRIANGLE = (Miz3_inline.theorem "@binding:int.ml:350:4:INT_ABS_TRIANGLE:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool)
    ((int_abs:int->int) ((int_add:int->int->int) (x:int) (y:int)))
    ((int_add:int->int->int) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) (y:int))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_TRIANGLE);
|miz});;
let INT_ABS_ZERO = (Miz3_inline.theorem "@binding:int.ml:351:4:INT_ABS_ZERO:0" {miz|!(x:int).
    ((int_abs:int->int) (x:int) = (int_of_num:num->int)0) =
    (x:int) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ABS_ZERO);
|miz});;
let INT_ADD2_SUB2 = (Miz3_inline.theorem "@binding:int.ml:352:4:INT_ADD2_SUB2:0" {miz|!(a:int) (b:int) (c:int) (d:int).
    (int_sub:int->int->int) ((int_add:int->int->int) (a:int) (b:int))
    ((int_add:int->int->int) (c:int) (d:int)) =
    (int_add:int->int->int) ((int_sub:int->int->int) (a:int) (c:int))
    ((int_sub:int->int->int) (b:int) (d:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD2_SUB2);
|miz});;
let INT_ADD_AC = (Miz3_inline.theorem "@binding:int.ml:353:4:INT_ADD_AC:0" {miz|parameter n m p be int;
(int_add:int->int->int) (m:int) (n:int) =
(int_add:int->int->int) (n:int) (m:int) /\
(int_add:int->int->int) ((int_add:int->int->int) (m:int) (n:int))
(p:int) =
(int_add:int->int->int) (m:int)
((int_add:int->int->int) (n:int) (p:int)) /\
(int_add:int->int->int) (m:int)
((int_add:int->int->int) (n:int) (p:int)) =
(int_add:int->int->int) (n:int)
((int_add:int->int->int) (m:int) (p:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_AC);
|miz});;
let INT_ADD_ASSOC = (Miz3_inline.theorem "@binding:int.ml:354:4:INT_ADD_ASSOC:0" {miz|!(x:int) (y:int) (z:int).
    (int_add:int->int->int) (x:int)
    ((int_add:int->int->int) (y:int) (z:int)) =
    (int_add:int->int->int) ((int_add:int->int->int) (x:int) (y:int))
    (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_ASSOC);
|miz});;
let INT_ADD_LDISTRIB = (Miz3_inline.theorem "@binding:int.ml:355:4:INT_ADD_LDISTRIB:0" {miz|!(x:int) (y:int) (z:int).
    (int_mul:int->int->int) (x:int)
    ((int_add:int->int->int) (y:int) (z:int)) =
    (int_add:int->int->int) ((int_mul:int->int->int) (x:int) (y:int))
    ((int_mul:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_LDISTRIB);
|miz});;
let INT_ADD_LID = (Miz3_inline.theorem "@binding:int.ml:356:4:INT_ADD_LID:0" {miz|!(x:int).
    (int_add:int->int->int) ((int_of_num:num->int)0) (x:int) = (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_LID);
|miz});;
let INT_ADD_LINV = (Miz3_inline.theorem "@binding:int.ml:357:4:INT_ADD_LINV:0" {miz|!(x:int).
    (int_add:int->int->int) ((int_neg:int->int) (x:int)) (x:int) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_LINV);
|miz});;
let INT_ADD_RDISTRIB = (Miz3_inline.theorem "@binding:int.ml:358:4:INT_ADD_RDISTRIB:0" {miz|!(x:int) (y:int) (z:int).
    (int_mul:int->int->int) ((int_add:int->int->int) (x:int) (y:int))
    (z:int) =
    (int_add:int->int->int) ((int_mul:int->int->int) (x:int) (z:int))
    ((int_mul:int->int->int) (y:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_RDISTRIB);
|miz});;
let INT_ADD_RID = (Miz3_inline.theorem "@binding:int.ml:359:4:INT_ADD_RID:0" {miz|!(x:int).
    (int_add:int->int->int) (x:int) ((int_of_num:num->int)0) = (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_RID);
|miz});;
let INT_ADD_RINV = (Miz3_inline.theorem "@binding:int.ml:360:4:INT_ADD_RINV:0" {miz|!(x:int).
    (int_add:int->int->int) (x:int) ((int_neg:int->int) (x:int)) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_RINV);
|miz});;
let INT_ADD_SUB = (Miz3_inline.theorem "@binding:int.ml:361:4:INT_ADD_SUB:0" {miz|!(x:int) (y:int).
    (int_sub:int->int->int) ((int_add:int->int->int) (x:int) (y:int))
    (x:int) =
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_SUB);
|miz});;
let INT_ADD_SUB2 = (Miz3_inline.theorem "@binding:int.ml:362:4:INT_ADD_SUB2:0" {miz|!(x:int) (y:int).
    (int_sub:int->int->int) (x:int)
    ((int_add:int->int->int) (x:int) (y:int)) =
    (int_neg:int->int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_SUB2);
|miz});;
let INT_ADD_SYM = (Miz3_inline.theorem "@binding:int.ml:363:4:INT_ADD_SYM:0" {miz|!(x:int) (y:int).
    (int_add:int->int->int) (x:int) (y:int) =
    (int_add:int->int->int) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ADD_SYM);
|miz});;
let INT_BOUNDS_LE = (Miz3_inline.theorem "@binding:int.ml:364:4:INT_BOUNDS_LE:0" {miz|!(x:int) (k:int).
    ((int_le:int->int->bool) ((int_neg:int->int) (k:int)) (x:int) /\
     (int_le:int->int->bool) (x:int) (k:int)) =
    (int_le:int->int->bool) ((int_abs:int->int) (x:int)) (k:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_BOUNDS_LE);
|miz});;
let INT_BOUNDS_LT = (Miz3_inline.theorem "@binding:int.ml:365:4:INT_BOUNDS_LT:0" {miz|!(x:int) (k:int).
    ((int_lt:int->int->bool) ((int_neg:int->int) (k:int)) (x:int) /\
     (int_lt:int->int->bool) (x:int) (k:int)) =
    (int_lt:int->int->bool) ((int_abs:int->int) (x:int)) (k:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_BOUNDS_LT);
|miz});;
let INT_DIFFSQ = (Miz3_inline.theorem "@binding:int.ml:366:4:INT_DIFFSQ:0" {miz|!(x:int) (y:int).
    (int_mul:int->int->int) ((int_add:int->int->int) (x:int) (y:int))
    ((int_sub:int->int->int) (x:int) (y:int)) =
    (int_sub:int->int->int) ((int_mul:int->int->int) (x:int) (x:int))
    ((int_mul:int->int->int) (y:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_DIFFSQ);
|miz});;
let INT_ENTIRE = (Miz3_inline.theorem "@binding:int.ml:367:4:INT_ENTIRE:0" {miz|!(x:int) (y:int).
    ((int_mul:int->int->int) (x:int) (y:int) = (int_of_num:num->int)0) =
    ((x:int) = (int_of_num:num->int)0 \/
     (y:int) = (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_ENTIRE);
|miz});;
let INT_EQ_ADD_LCANCEL = (Miz3_inline.theorem "@binding:int.ml:368:4:INT_EQ_ADD_LCANCEL:0" {miz|!(x:int) (y:int) (z:int).
    ((int_add:int->int->int) (x:int) (y:int) =
     (int_add:int->int->int) (x:int) (z:int)) =
    (y:int) =
    (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_ADD_LCANCEL);
|miz});;
let INT_EQ_ADD_LCANCEL_0 = (Miz3_inline.theorem "@binding:int.ml:369:4:INT_EQ_ADD_LCANCEL_0:0" {miz|!(x:int) (y:int).
    ((int_add:int->int->int) (x:int) (y:int) = (x:int)) =
    (y:int) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_ADD_LCANCEL_0);
|miz});;
let INT_EQ_ADD_RCANCEL = (Miz3_inline.theorem "@binding:int.ml:370:4:INT_EQ_ADD_RCANCEL:0" {miz|!(x:int) (y:int) (z:int).
    ((int_add:int->int->int) (x:int) (z:int) =
     (int_add:int->int->int) (y:int) (z:int)) =
    (x:int) =
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_ADD_RCANCEL);
|miz});;
let INT_EQ_ADD_RCANCEL_0 = (Miz3_inline.theorem "@binding:int.ml:371:4:INT_EQ_ADD_RCANCEL_0:0" {miz|!(x:int) (y:int).
    ((int_add:int->int->int) (x:int) (y:int) = (y:int)) =
    (x:int) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_ADD_RCANCEL_0);
|miz});;
let INT_EQ_IMP_LE = (Miz3_inline.theorem "@binding:int.ml:372:4:INT_EQ_IMP_LE:0" {miz|!(x:int) (y:int).
    (x:int) = (y:int) ==> (int_le:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_IMP_LE);
|miz});;
let INT_EQ_LCANCEL_IMP = (Miz3_inline.theorem "@binding:int.ml:373:4:INT_EQ_LCANCEL_IMP:0" {miz|!(x:int) (y:int) (z:int).
    ~((z:int) = (int_of_num:num->int)0) /\
    (int_mul:int->int->int) (z:int) (x:int) =
    (int_mul:int->int->int) (z:int) (y:int)
    ==> (x:int) = (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_LCANCEL_IMP);
|miz});;
let INT_EQ_MUL_LCANCEL = (Miz3_inline.theorem "@binding:int.ml:374:4:INT_EQ_MUL_LCANCEL:0" {miz|!(x:int) (y:int) (z:int).
    ((int_mul:int->int->int) (x:int) (y:int) =
     (int_mul:int->int->int) (x:int) (z:int)) =
    ((x:int) = (int_of_num:num->int)0 \/ (y:int) = (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_MUL_LCANCEL);
|miz});;
let INT_EQ_MUL_RCANCEL = (Miz3_inline.theorem "@binding:int.ml:375:4:INT_EQ_MUL_RCANCEL:0" {miz|!(x:int) (y:int) (z:int).
    ((int_mul:int->int->int) (x:int) (z:int) =
     (int_mul:int->int->int) (y:int) (z:int)) =
    ((x:int) = (y:int) \/ (z:int) = (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_MUL_RCANCEL);
|miz});;
let INT_EQ_NEG2 = (Miz3_inline.theorem "@binding:int.ml:376:4:INT_EQ_NEG2:0" {miz|!(x:int) (y:int).
    ((int_neg:int->int) (x:int) = (int_neg:int->int) (y:int)) =
    (x:int) =
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_NEG2);
|miz});;
let INT_EQ_RCANCEL_IMP = (Miz3_inline.theorem "@binding:int.ml:377:4:INT_EQ_RCANCEL_IMP:0" {miz|!(x:int) (y:int) (z:int).
    ~((z:int) = (int_of_num:num->int)0) /\
    (int_mul:int->int->int) (x:int) (z:int) =
    (int_mul:int->int->int) (y:int) (z:int)
    ==> (x:int) = (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_RCANCEL_IMP);
|miz});;
let INT_EQ_SGN_ABS = (Miz3_inline.theorem "@binding:int.ml:378:4:INT_EQ_SGN_ABS:0" {miz|!(x:int) (y:int).
    ((x:int) = (y:int)) =
    ((int_sgn:int->int) (x:int) = (int_sgn:int->int) (y:int) /\
     (int_abs:int->int) (x:int) = (int_abs:int->int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_SGN_ABS);
|miz});;
let INT_EQ_SQUARE_ABS = (Miz3_inline.theorem "@binding:int.ml:379:4:INT_EQ_SQUARE_ABS:0" {miz|!(x:int) (y:int).
    ((int_abs:int->int) (x:int) = (int_abs:int->int) (y:int)) =
    (int_pow:int->num->int) (x:int) 2 =
    (int_pow:int->num->int) (y:int) 2 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_SQUARE_ABS);
|miz});;
let INT_EQ_SUB_LADD = (Miz3_inline.theorem "@binding:int.ml:380:4:INT_EQ_SUB_LADD:0" {miz|!(x:int) (y:int) (z:int).
    ((x:int) = (int_sub:int->int->int) (y:int) (z:int)) =
    (int_add:int->int->int) (x:int) (z:int) =
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_SUB_LADD);
|miz});;
let INT_EQ_SUB_RADD = (Miz3_inline.theorem "@binding:int.ml:381:4:INT_EQ_SUB_RADD:0" {miz|!(x:int) (y:int) (z:int).
    ((int_sub:int->int->int) (x:int) (y:int) = (z:int)) =
    (x:int) =
    (int_add:int->int->int) (z:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EQ_SUB_RADD);
|miz});;
let INT_EVENPOW_ABS = (Miz3_inline.theorem "@binding:int.ml:382:4:INT_EVENPOW_ABS:0" {miz|!(x:int) (n:num).
    (EVEN:num->bool) (n:num)
    ==> (int_pow:int->num->int) ((int_abs:int->int) (x:int)) (n:num) =
        (int_pow:int->num->int) (x:int) (n:num) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_EVENPOW_ABS);
|miz});;
let INT_LET_ADD = (Miz3_inline.theorem "@binding:int.ml:383:4:INT_LET_ADD:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_add:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LET_ADD);
|miz});;
let INT_LET_ADD2 = (Miz3_inline.theorem "@binding:int.ml:384:4:INT_LET_ADD2:0" {miz|!(w:int) (x:int) (y:int) (z:int).
    (int_le:int->int->bool) (w:int) (x:int) /\
    (int_lt:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_add:int->int->int) (w:int) (y:int))
        ((int_add:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LET_ADD2);
|miz});;
let INT_LET_ANTISYM = (Miz3_inline.theorem "@binding:int.ml:385:4:INT_LET_ANTISYM:0" {miz|!(x:int) (y:int).
    ~((int_le:int->int->bool) (x:int) (y:int) /\
      (int_lt:int->int->bool) (y:int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LET_ANTISYM);
|miz});;
let INT_LET_TOTAL = (Miz3_inline.theorem "@binding:int.ml:386:4:INT_LET_TOTAL:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int) (y:int) \/
    (int_lt:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LET_TOTAL);
|miz});;
let INT_LET_TRANS = (Miz3_inline.theorem "@binding:int.ml:387:4:INT_LET_TRANS:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) (x:int) (y:int) /\
    (int_lt:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool) (x:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LET_TRANS);
|miz});;
let INT_LE_01 = (Miz3_inline.theorem "@binding:int.ml:388:4:INT_LE_01:0" {miz|(int_le:int->int->bool) ((int_of_num:num->int)0)
((int_of_num:num->int)1) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_01);
|miz});;
let INT_LE_ADD = (Miz3_inline.theorem "@binding:int.ml:389:4:INT_LE_ADD:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int)
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_add:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_ADD);
|miz});;
let INT_LE_ADD2 = (Miz3_inline.theorem "@binding:int.ml:390:4:INT_LE_ADD2:0" {miz|!(w:int) (x:int) (y:int) (z:int).
    (int_le:int->int->bool) (w:int) (x:int) /\
    (int_le:int->int->bool) (y:int) (z:int)
    ==> (int_le:int->int->bool)
        ((int_add:int->int->int) (w:int) (y:int))
        ((int_add:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_ADD2);
|miz});;
let INT_LE_ADDL = (Miz3_inline.theorem "@binding:int.ml:391:4:INT_LE_ADDL:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (y:int)
    ((int_add:int->int->int) (x:int) (y:int)) =
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_ADDL);
|miz});;
let INT_LE_ADDR = (Miz3_inline.theorem "@binding:int.ml:392:4:INT_LE_ADDR:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int)
    ((int_add:int->int->int) (x:int) (y:int)) =
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_ADDR);
|miz});;
let INT_LE_ANTISYM = (Miz3_inline.theorem "@binding:int.ml:393:4:INT_LE_ANTISYM:0" {miz|!(x:int) (y:int).
    ((int_le:int->int->bool) (x:int) (y:int) /\
     (int_le:int->int->bool) (y:int) (x:int)) =
    (x:int) =
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_ANTISYM);
|miz});;
let INT_LE_DOUBLE = (Miz3_inline.theorem "@binding:int.ml:394:4:INT_LE_DOUBLE:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_add:int->int->int) (x:int) (x:int)) =
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_DOUBLE);
|miz});;
let INT_LE_LADD = (Miz3_inline.theorem "@binding:int.ml:395:4:INT_LE_LADD:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) ((int_add:int->int->int) (x:int) (y:int))
    ((int_add:int->int->int) (x:int) (z:int)) =
    (int_le:int->int->bool) (y:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_LADD);
|miz});;
let INT_LE_LADD_IMP = (Miz3_inline.theorem "@binding:int.ml:396:4:INT_LE_LADD_IMP:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) (y:int) (z:int)
    ==> (int_le:int->int->bool)
        ((int_add:int->int->int) (x:int) (y:int))
        ((int_add:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_LADD_IMP);
|miz});;
let INT_LE_LCANCEL_IMP = (Miz3_inline.theorem "@binding:int.ml:397:4:INT_LE_LCANCEL_IMP:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) ((int_mul:int->int->int) (x:int) (y:int))
    ((int_mul:int->int->int) (x:int) (z:int))
    ==> (int_le:int->int->bool) (y:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_LCANCEL_IMP);
|miz});;
let INT_LE_LMUL = (Miz3_inline.theorem "@binding:int.ml:398:4:INT_LE_LMUL:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) (y:int) (z:int)
    ==> (int_le:int->int->bool)
        ((int_mul:int->int->int) (x:int) (y:int))
        ((int_mul:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_LMUL);
|miz});;
let INT_LE_LMUL_EQ = (Miz3_inline.theorem "@binding:int.ml:399:4:INT_LE_LMUL_EQ:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (z:int)
    ==> (int_le:int->int->bool)
        ((int_mul:int->int->int) (z:int) (x:int))
        ((int_mul:int->int->int) (z:int) (y:int)) =
        (int_le:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_LMUL_EQ);
|miz});;
let INT_LE_LNEG = (Miz3_inline.theorem "@binding:int.ml:400:4:INT_LE_LNEG:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_neg:int->int) (x:int)) (y:int) =
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_add:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_LNEG);
|miz});;
let INT_LE_LT = (Miz3_inline.theorem "@binding:int.ml:401:4:INT_LE_LT:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int) (y:int) =
    ((int_lt:int->int->bool) (x:int) (y:int) \/ (x:int) = (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_LT);
|miz});;
let INT_LE_MAX = (Miz3_inline.theorem "@binding:int.ml:402:4:INT_LE_MAX:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) (z:int)
    ((int_max:int->int->int) (x:int) (y:int)) =
    ((int_le:int->int->bool) (z:int) (x:int) \/
     (int_le:int->int->bool) (z:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_MAX);
|miz});;
let INT_LE_MIN = (Miz3_inline.theorem "@binding:int.ml:403:4:INT_LE_MIN:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) (z:int)
    ((int_min:int->int->int) (x:int) (y:int)) =
    ((int_le:int->int->bool) (z:int) (x:int) /\
     (int_le:int->int->bool) (z:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_MIN);
|miz});;
let INT_LE_MUL = (Miz3_inline.theorem "@binding:int.ml:404:4:INT_LE_MUL:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int)
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_mul:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_MUL);
|miz});;
let INT_LE_MUL2 = (Miz3_inline.theorem "@binding:int.ml:405:4:INT_LE_MUL2:0" {miz|!(w:int) (x:int) (y:int) (z:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (w:int) /\
    (int_le:int->int->bool) (w:int) (x:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
    (int_le:int->int->bool) (y:int) (z:int)
    ==> (int_le:int->int->bool)
        ((int_mul:int->int->int) (w:int) (y:int))
        ((int_mul:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_MUL2);
|miz});;
let INT_LE_MUL_EQ = (Miz3_inline.theorem "@binding:int.ml:406:4:INT_LE_MUL_EQ:0" {miz|(!(x:int) (y:int).
     (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int)
     ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
         ((int_mul:int->int->int) (x:int) (y:int)) =
         (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int)) /\
(!(x:int) (y:int).
     (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int)
     ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
         ((int_mul:int->int->int) (x:int) (y:int)) =
         (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_MUL_EQ);
|miz});;
let INT_LE_NEG2 = (Miz3_inline.theorem "@binding:int.ml:407:4:INT_LE_NEG2:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_neg:int->int) (x:int))
    ((int_neg:int->int) (y:int)) =
    (int_le:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_NEG2);
|miz});;
let INT_LE_NEGL = (Miz3_inline.theorem "@binding:int.ml:408:4:INT_LE_NEGL:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_neg:int->int) (x:int)) (x:int) =
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_NEGL);
|miz});;
let INT_LE_NEGR = (Miz3_inline.theorem "@binding:int.ml:409:4:INT_LE_NEGR:0" {miz|!(x:int).
    (int_le:int->int->bool) (x:int) ((int_neg:int->int) (x:int)) =
    (int_le:int->int->bool) (x:int) ((int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_NEGR);
|miz});;
let INT_LE_NEGTOTAL = (Miz3_inline.theorem "@binding:int.ml:410:4:INT_LE_NEGTOTAL:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) \/
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_neg:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_NEGTOTAL);
|miz});;
let INT_LE_POW2 = (Miz3_inline.theorem "@binding:int.ml:411:4:INT_LE_POW2:0" {miz|!(n:num).
    (int_le:int->int->bool) ((int_of_num:num->int)1)
    ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_POW2);
|miz});;
let INT_LE_POW_2 = (Miz3_inline.theorem "@binding:int.ml:412:4:INT_LE_POW_2:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_pow:int->num->int) (x:int) 2) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_POW_2);
|miz});;
let INT_LE_RADD = (Miz3_inline.theorem "@binding:int.ml:413:4:INT_LE_RADD:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) ((int_add:int->int->int) (x:int) (z:int))
    ((int_add:int->int->int) (y:int) (z:int)) =
    (int_le:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_RADD);
|miz});;
let INT_LE_RCANCEL_IMP = (Miz3_inline.theorem "@binding:int.ml:414:4:INT_LE_RCANCEL_IMP:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (z:int) /\
    (int_le:int->int->bool) ((int_mul:int->int->int) (x:int) (z:int))
    ((int_mul:int->int->int) (y:int) (z:int))
    ==> (int_le:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_RCANCEL_IMP);
|miz});;
let INT_LE_REFL = (Miz3_inline.theorem "@binding:int.ml:415:4:INT_LE_REFL:0" {miz|!(x:int). (int_le:int->int->bool) (x:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_REFL);
|miz});;
let INT_LE_RMUL = (Miz3_inline.theorem "@binding:int.ml:416:4:INT_LE_RMUL:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) (x:int) (y:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (z:int)
    ==> (int_le:int->int->bool)
        ((int_mul:int->int->int) (x:int) (z:int))
        ((int_mul:int->int->int) (y:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_RMUL);
|miz});;
let INT_LE_RMUL_EQ = (Miz3_inline.theorem "@binding:int.ml:417:4:INT_LE_RMUL_EQ:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (z:int)
    ==> (int_le:int->int->bool)
        ((int_mul:int->int->int) (x:int) (z:int))
        ((int_mul:int->int->int) (y:int) (z:int)) =
        (int_le:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_RMUL_EQ);
|miz});;
let INT_LE_RNEG = (Miz3_inline.theorem "@binding:int.ml:418:4:INT_LE_RNEG:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int) ((int_neg:int->int) (y:int)) =
    (int_le:int->int->bool) ((int_add:int->int->int) (x:int) (y:int))
    ((int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_RNEG);
|miz});;
let INT_LE_SQUARE = (Miz3_inline.theorem "@binding:int.ml:419:4:INT_LE_SQUARE:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_mul:int->int->int) (x:int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_SQUARE);
|miz});;
let INT_LE_SQUARE_ABS = (Miz3_inline.theorem "@binding:int.ml:420:4:INT_LE_SQUARE_ABS:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) (y:int)) =
    (int_le:int->int->bool) ((int_pow:int->num->int) (x:int) 2)
    ((int_pow:int->num->int) (y:int) 2) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_SQUARE_ABS);
|miz});;
let INT_LE_SUB_LADD = (Miz3_inline.theorem "@binding:int.ml:421:4:INT_LE_SUB_LADD:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) (x:int)
    ((int_sub:int->int->int) (y:int) (z:int)) =
    (int_le:int->int->bool) ((int_add:int->int->int) (x:int) (z:int))
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_SUB_LADD);
|miz});;
let INT_LE_SUB_RADD = (Miz3_inline.theorem "@binding:int.ml:422:4:INT_LE_SUB_RADD:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) ((int_sub:int->int->int) (x:int) (y:int))
    (z:int) =
    (int_le:int->int->bool) (x:int)
    ((int_add:int->int->int) (z:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_SUB_RADD);
|miz});;
let INT_LE_TOTAL = (Miz3_inline.theorem "@binding:int.ml:423:4:INT_LE_TOTAL:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int) (y:int) \/
    (int_le:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_TOTAL);
|miz});;
let INT_LE_TRANS = (Miz3_inline.theorem "@binding:int.ml:424:4:INT_LE_TRANS:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) (x:int) (y:int) /\
    (int_le:int->int->bool) (y:int) (z:int)
    ==> (int_le:int->int->bool) (x:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LE_TRANS);
|miz});;
let INT_LNEG_UNIQ = (Miz3_inline.theorem "@binding:int.ml:425:4:INT_LNEG_UNIQ:0" {miz|!(x:int) (y:int).
    ((int_add:int->int->int) (x:int) (y:int) = (int_of_num:num->int)0) =
    (x:int) =
    (int_neg:int->int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LNEG_UNIQ);
|miz});;
let INT_LTE_ADD = (Miz3_inline.theorem "@binding:int.ml:426:4:INT_LTE_ADD:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_add:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LTE_ADD);
|miz});;
let INT_LTE_ADD2 = (Miz3_inline.theorem "@binding:int.ml:427:4:INT_LTE_ADD2:0" {miz|!(w:int) (x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (w:int) (x:int) /\
    (int_le:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_add:int->int->int) (w:int) (y:int))
        ((int_add:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LTE_ADD2);
|miz});;
let INT_LTE_ANTISYM = (Miz3_inline.theorem "@binding:int.ml:428:4:INT_LTE_ANTISYM:0" {miz|!(x:int) (y:int).
    ~((int_lt:int->int->bool) (x:int) (y:int) /\
      (int_le:int->int->bool) (y:int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LTE_ANTISYM);
|miz});;
let INT_LTE_TOTAL = (Miz3_inline.theorem "@binding:int.ml:429:4:INT_LTE_TOTAL:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (x:int) (y:int) \/
    (int_le:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LTE_TOTAL);
|miz});;
let INT_LTE_TRANS = (Miz3_inline.theorem "@binding:int.ml:430:4:INT_LTE_TRANS:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (x:int) (y:int) /\
    (int_le:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool) (x:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LTE_TRANS);
|miz});;
let INT_LT_01 = (Miz3_inline.theorem "@binding:int.ml:431:4:INT_LT_01:0" {miz|(int_lt:int->int->bool) ((int_of_num:num->int)0)
((int_of_num:num->int)1) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_01);
|miz});;
let INT_LT_ADD = (Miz3_inline.theorem "@binding:int.ml:432:4:INT_LT_ADD:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_add:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ADD);
|miz});;
let INT_LT_ADD1 = (Miz3_inline.theorem "@binding:int.ml:433:4:INT_LT_ADD1:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int) (y:int)
    ==> (int_lt:int->int->bool) (x:int)
        ((int_add:int->int->int) (y:int) ((int_of_num:num->int)1)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ADD1);
|miz});;
let INT_LT_ADD2 = (Miz3_inline.theorem "@binding:int.ml:434:4:INT_LT_ADD2:0" {miz|!(w:int) (x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (w:int) (x:int) /\
    (int_lt:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_add:int->int->int) (w:int) (y:int))
        ((int_add:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ADD2);
|miz});;
let INT_LT_ADDL = (Miz3_inline.theorem "@binding:int.ml:435:4:INT_LT_ADDL:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (y:int)
    ((int_add:int->int->int) (x:int) (y:int)) =
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ADDL);
|miz});;
let INT_LT_ADDNEG = (Miz3_inline.theorem "@binding:int.ml:436:4:INT_LT_ADDNEG:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (y:int)
    ((int_add:int->int->int) (x:int) ((int_neg:int->int) (z:int))) =
    (int_lt:int->int->bool) ((int_add:int->int->int) (y:int) (z:int))
    (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ADDNEG);
|miz});;
let INT_LT_ADDNEG2 = (Miz3_inline.theorem "@binding:int.ml:437:4:INT_LT_ADDNEG2:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool)
    ((int_add:int->int->int) (x:int) ((int_neg:int->int) (y:int)))
    (z:int) =
    (int_lt:int->int->bool) (x:int)
    ((int_add:int->int->int) (z:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ADDNEG2);
|miz});;
let INT_LT_ADDR = (Miz3_inline.theorem "@binding:int.ml:438:4:INT_LT_ADDR:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (x:int)
    ((int_add:int->int->int) (x:int) (y:int)) =
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ADDR);
|miz});;
let INT_LT_ADD_SUB = (Miz3_inline.theorem "@binding:int.ml:439:4:INT_LT_ADD_SUB:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_add:int->int->int) (x:int) (y:int))
    (z:int) =
    (int_lt:int->int->bool) (x:int)
    ((int_sub:int->int->int) (z:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ADD_SUB);
|miz});;
let INT_LT_ANTISYM = (Miz3_inline.theorem "@binding:int.ml:440:4:INT_LT_ANTISYM:0" {miz|!(x:int) (y:int).
    ~((int_lt:int->int->bool) (x:int) (y:int) /\
      (int_lt:int->int->bool) (y:int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_ANTISYM);
|miz});;
let INT_LT_GT = (Miz3_inline.theorem "@binding:int.ml:441:4:INT_LT_GT:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (x:int) (y:int)
    ==> ~(int_lt:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_GT);
|miz});;
let INT_LT_IMP_LE = (Miz3_inline.theorem "@binding:int.ml:442:4:INT_LT_IMP_LE:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (x:int) (y:int)
    ==> (int_le:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_IMP_LE);
|miz});;
let INT_LT_IMP_NE = (Miz3_inline.theorem "@binding:int.ml:443:4:INT_LT_IMP_NE:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (x:int) (y:int) ==> ~((x:int) = (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_IMP_NE);
|miz});;
let INT_LT_LADD = (Miz3_inline.theorem "@binding:int.ml:444:4:INT_LT_LADD:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_add:int->int->int) (x:int) (y:int))
    ((int_add:int->int->int) (x:int) (z:int)) =
    (int_lt:int->int->bool) (y:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_LADD);
|miz});;
let INT_LT_LADD_IMP = (Miz3_inline.theorem "@binding:int.ml:445:4:INT_LT_LADD_IMP:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_add:int->int->int) (x:int) (y:int))
        ((int_add:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_LADD_IMP);
|miz});;
let INT_LT_LCANCEL_IMP = (Miz3_inline.theorem "@binding:int.ml:446:4:INT_LT_LCANCEL_IMP:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_lt:int->int->bool) ((int_mul:int->int->int) (x:int) (y:int))
    ((int_mul:int->int->int) (x:int) (z:int))
    ==> (int_lt:int->int->bool) (y:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_LCANCEL_IMP);
|miz});;
let INT_LT_LE = (Miz3_inline.theorem "@binding:int.ml:447:4:INT_LT_LE:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (x:int) (y:int) =
    ((int_le:int->int->bool) (x:int) (y:int) /\ ~((x:int) = (y:int))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_LE);
|miz});;
let INT_LT_LMUL = (Miz3_inline.theorem "@binding:int.ml:448:4:INT_LT_LMUL:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_lt:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_mul:int->int->int) (x:int) (y:int))
        ((int_mul:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_LMUL);
|miz});;
let INT_LT_LMUL_EQ = (Miz3_inline.theorem "@binding:int.ml:449:4:INT_LT_LMUL_EQ:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_mul:int->int->int) (z:int) (x:int))
        ((int_mul:int->int->int) (z:int) (y:int)) =
        (int_lt:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_LMUL_EQ);
|miz});;
let INT_LT_LNEG = (Miz3_inline.theorem "@binding:int.ml:450:4:INT_LT_LNEG:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) ((int_neg:int->int) (x:int)) (y:int) =
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_add:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_LNEG);
|miz});;
let INT_LT_MAX = (Miz3_inline.theorem "@binding:int.ml:451:4:INT_LT_MAX:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (z:int)
    ((int_max:int->int->int) (x:int) (y:int)) =
    ((int_lt:int->int->bool) (z:int) (x:int) \/
     (int_lt:int->int->bool) (z:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_MAX);
|miz});;
let INT_LT_MIN = (Miz3_inline.theorem "@binding:int.ml:452:4:INT_LT_MIN:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (z:int)
    ((int_min:int->int->int) (x:int) (y:int)) =
    ((int_lt:int->int->bool) (z:int) (x:int) /\
     (int_lt:int->int->bool) (z:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_MIN);
|miz});;
let INT_LT_MUL = (Miz3_inline.theorem "@binding:int.ml:453:4:INT_LT_MUL:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_mul:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_MUL);
|miz});;
let INT_LT_MUL2 = (Miz3_inline.theorem "@binding:int.ml:454:4:INT_LT_MUL2:0" {miz|!(w:int) (x:int) (y:int) (z:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (w:int) /\
    (int_lt:int->int->bool) (w:int) (x:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
    (int_lt:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_mul:int->int->int) (w:int) (y:int))
        ((int_mul:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_MUL2);
|miz});;
let INT_LT_MUL_EQ = (Miz3_inline.theorem "@binding:int.ml:455:4:INT_LT_MUL_EQ:0" {miz|(!(x:int) (y:int).
     (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int)
     ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
         ((int_mul:int->int->int) (x:int) (y:int)) =
         (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int)) /\
(!(x:int) (y:int).
     (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int)
     ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
         ((int_mul:int->int->int) (x:int) (y:int)) =
         (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_MUL_EQ);
|miz});;
let INT_LT_NEG2 = (Miz3_inline.theorem "@binding:int.ml:456:4:INT_LT_NEG2:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) ((int_neg:int->int) (x:int))
    ((int_neg:int->int) (y:int)) =
    (int_lt:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_NEG2);
|miz});;
let INT_LT_NEGTOTAL = (Miz3_inline.theorem "@binding:int.ml:457:4:INT_LT_NEGTOTAL:0" {miz|!(x:int).
    (x:int) = (int_of_num:num->int)0 \/
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) \/
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_neg:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_NEGTOTAL);
|miz});;
let INT_LT_POW2 = (Miz3_inline.theorem "@binding:int.ml:458:4:INT_LT_POW2:0" {miz|!(n:num).
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_pow:int->num->int) ((int_of_num:num->int)2) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_POW2);
|miz});;
let INT_LT_POW_2 = (Miz3_inline.theorem "@binding:int.ml:459:4:INT_LT_POW_2:0" {miz|!(x:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_pow:int->num->int) (x:int) 2) =
    ~((x:int) = (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_POW_2);
|miz});;
let INT_LT_RADD = (Miz3_inline.theorem "@binding:int.ml:460:4:INT_LT_RADD:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_add:int->int->int) (x:int) (z:int))
    ((int_add:int->int->int) (y:int) (z:int)) =
    (int_lt:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_RADD);
|miz});;
let INT_LT_RCANCEL_IMP = (Miz3_inline.theorem "@binding:int.ml:461:4:INT_LT_RCANCEL_IMP:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (z:int) /\
    (int_lt:int->int->bool) ((int_mul:int->int->int) (x:int) (z:int))
    ((int_mul:int->int->int) (y:int) (z:int))
    ==> (int_lt:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_RCANCEL_IMP);
|miz});;
let INT_LT_REFL = (Miz3_inline.theorem "@binding:int.ml:462:4:INT_LT_REFL:0" {miz|!(x:int). ~(int_lt:int->int->bool) (x:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_REFL);
|miz});;
let INT_LT_RMUL = (Miz3_inline.theorem "@binding:int.ml:463:4:INT_LT_RMUL:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (x:int) (y:int) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_mul:int->int->int) (x:int) (z:int))
        ((int_mul:int->int->int) (y:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_RMUL);
|miz});;
let INT_LT_RMUL_EQ = (Miz3_inline.theorem "@binding:int.ml:464:4:INT_LT_RMUL_EQ:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (z:int)
    ==> (int_lt:int->int->bool)
        ((int_mul:int->int->int) (x:int) (z:int))
        ((int_mul:int->int->int) (y:int) (z:int)) =
        (int_lt:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_RMUL_EQ);
|miz});;
let INT_LT_RNEG = (Miz3_inline.theorem "@binding:int.ml:465:4:INT_LT_RNEG:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) (x:int) ((int_neg:int->int) (y:int)) =
    (int_lt:int->int->bool) ((int_add:int->int->int) (x:int) (y:int))
    ((int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_RNEG);
|miz});;
let INT_LT_SQUARE = (Miz3_inline.theorem "@binding:int.ml:466:4:INT_LT_SQUARE:0" {miz|!(x:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_mul:int->int->int) (x:int) (x:int)) =
    ~((x:int) = (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_SQUARE);
|miz});;
let INT_LT_SQUARE_ABS = (Miz3_inline.theorem "@binding:int.ml:467:4:INT_LT_SQUARE_ABS:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) (y:int)) =
    (int_lt:int->int->bool) ((int_pow:int->num->int) (x:int) 2)
    ((int_pow:int->num->int) (y:int) 2) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_SQUARE_ABS);
|miz});;
let INT_LT_SUB_LADD = (Miz3_inline.theorem "@binding:int.ml:468:4:INT_LT_SUB_LADD:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (x:int)
    ((int_sub:int->int->int) (y:int) (z:int)) =
    (int_lt:int->int->bool) ((int_add:int->int->int) (x:int) (z:int))
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_SUB_LADD);
|miz});;
let INT_LT_SUB_RADD = (Miz3_inline.theorem "@binding:int.ml:469:4:INT_LT_SUB_RADD:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_sub:int->int->int) (x:int) (y:int))
    (z:int) =
    (int_lt:int->int->bool) (x:int)
    ((int_add:int->int->int) (z:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_SUB_RADD);
|miz});;
let INT_LT_TOTAL = (Miz3_inline.theorem "@binding:int.ml:470:4:INT_LT_TOTAL:0" {miz|!(x:int) (y:int).
    (x:int) = (y:int) \/
    (int_lt:int->int->bool) (x:int) (y:int) \/
    (int_lt:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_TOTAL);
|miz});;
let INT_LT_TRANS = (Miz3_inline.theorem "@binding:int.ml:471:4:INT_LT_TRANS:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) (x:int) (y:int) /\
    (int_lt:int->int->bool) (y:int) (z:int)
    ==> (int_lt:int->int->bool) (x:int) (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_TRANS);
|miz});;
let INT_MAX_ACI = (Miz3_inline.theorem "@binding:int.ml:472:4:INT_MAX_ACI:0" {miz|parameter z x y be int;
(int_max:int->int->int) (x:int) (y:int) =
(int_max:int->int->int) (y:int) (x:int) /\
(int_max:int->int->int) ((int_max:int->int->int) (x:int) (y:int))
(z:int) =
(int_max:int->int->int) (x:int)
((int_max:int->int->int) (y:int) (z:int)) /\
(int_max:int->int->int) (x:int)
((int_max:int->int->int) (y:int) (z:int)) =
(int_max:int->int->int) (y:int)
((int_max:int->int->int) (x:int) (z:int)) /\
(int_max:int->int->int) (x:int) (x:int) = (x:int) /\
(int_max:int->int->int) (x:int)
((int_max:int->int->int) (x:int) (y:int)) =
(int_max:int->int->int) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MAX_ACI);
|miz});;
let INT_MAX_ASSOC = (Miz3_inline.theorem "@binding:int.ml:473:4:INT_MAX_ASSOC:0" {miz|!(x:int) (y:int) (z:int).
    (int_max:int->int->int) (x:int)
    ((int_max:int->int->int) (y:int) (z:int)) =
    (int_max:int->int->int) ((int_max:int->int->int) (x:int) (y:int))
    (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MAX_ASSOC);
|miz});;
let INT_MAX_LE = (Miz3_inline.theorem "@binding:int.ml:474:4:INT_MAX_LE:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) ((int_max:int->int->int) (x:int) (y:int))
    (z:int) =
    ((int_le:int->int->bool) (x:int) (z:int) /\
     (int_le:int->int->bool) (y:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MAX_LE);
|miz});;
let INT_MAX_LT = (Miz3_inline.theorem "@binding:int.ml:475:4:INT_MAX_LT:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_max:int->int->int) (x:int) (y:int))
    (z:int) =
    ((int_lt:int->int->bool) (x:int) (z:int) /\
     (int_lt:int->int->bool) (y:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MAX_LT);
|miz});;
let INT_MAX_MAX = (Miz3_inline.theorem "@binding:int.ml:476:4:INT_MAX_MAX:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int)
    ((int_max:int->int->int) (x:int) (y:int)) /\
    (int_le:int->int->bool) (y:int)
    ((int_max:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MAX_MAX);
|miz});;
let INT_MAX_MIN = (Miz3_inline.theorem "@binding:int.ml:477:4:INT_MAX_MIN:0" {miz|!(x:int) (y:int).
    (int_max:int->int->int) (x:int) (y:int) =
    (int_neg:int->int)
    ((int_min:int->int->int) ((int_neg:int->int) (x:int))
    ((int_neg:int->int) (y:int))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MAX_MIN);
|miz});;
let INT_MAX_SYM = (Miz3_inline.theorem "@binding:int.ml:478:4:INT_MAX_SYM:0" {miz|!(x:int) (y:int).
    (int_max:int->int->int) (x:int) (y:int) =
    (int_max:int->int->int) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MAX_SYM);
|miz});;
let INT_MIN_ACI = (Miz3_inline.theorem "@binding:int.ml:479:4:INT_MIN_ACI:0" {miz|parameter z x y be int;
(int_min:int->int->int) (x:int) (y:int) =
(int_min:int->int->int) (y:int) (x:int) /\
(int_min:int->int->int) ((int_min:int->int->int) (x:int) (y:int))
(z:int) =
(int_min:int->int->int) (x:int)
((int_min:int->int->int) (y:int) (z:int)) /\
(int_min:int->int->int) (x:int)
((int_min:int->int->int) (y:int) (z:int)) =
(int_min:int->int->int) (y:int)
((int_min:int->int->int) (x:int) (z:int)) /\
(int_min:int->int->int) (x:int) (x:int) = (x:int) /\
(int_min:int->int->int) (x:int)
((int_min:int->int->int) (x:int) (y:int)) =
(int_min:int->int->int) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MIN_ACI);
|miz});;
let INT_MIN_ASSOC = (Miz3_inline.theorem "@binding:int.ml:480:4:INT_MIN_ASSOC:0" {miz|!(x:int) (y:int) (z:int).
    (int_min:int->int->int) (x:int)
    ((int_min:int->int->int) (y:int) (z:int)) =
    (int_min:int->int->int) ((int_min:int->int->int) (x:int) (y:int))
    (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MIN_ASSOC);
|miz});;
let INT_MIN_LE = (Miz3_inline.theorem "@binding:int.ml:481:4:INT_MIN_LE:0" {miz|!(x:int) (y:int) (z:int).
    (int_le:int->int->bool) ((int_min:int->int->int) (x:int) (y:int))
    (z:int) =
    ((int_le:int->int->bool) (x:int) (z:int) \/
     (int_le:int->int->bool) (y:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MIN_LE);
|miz});;
let INT_MIN_LT = (Miz3_inline.theorem "@binding:int.ml:482:4:INT_MIN_LT:0" {miz|!(x:int) (y:int) (z:int).
    (int_lt:int->int->bool) ((int_min:int->int->int) (x:int) (y:int))
    (z:int) =
    ((int_lt:int->int->bool) (x:int) (z:int) \/
     (int_lt:int->int->bool) (y:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MIN_LT);
|miz});;
let INT_MIN_MAX = (Miz3_inline.theorem "@binding:int.ml:483:4:INT_MIN_MAX:0" {miz|!(x:int) (y:int).
    (int_min:int->int->int) (x:int) (y:int) =
    (int_neg:int->int)
    ((int_max:int->int->int) ((int_neg:int->int) (x:int))
    ((int_neg:int->int) (y:int))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MIN_MAX);
|miz});;
let INT_MIN_MIN = (Miz3_inline.theorem "@binding:int.ml:484:4:INT_MIN_MIN:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_min:int->int->int) (x:int) (y:int))
    (x:int) /\
    (int_le:int->int->bool) ((int_min:int->int->int) (x:int) (y:int))
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MIN_MIN);
|miz});;
let INT_MIN_SYM = (Miz3_inline.theorem "@binding:int.ml:485:4:INT_MIN_SYM:0" {miz|!(x:int) (y:int).
    (int_min:int->int->int) (x:int) (y:int) =
    (int_min:int->int->int) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MIN_SYM);
|miz});;
let INT_MUL_2 = (Miz3_inline.theorem "@binding:int.ml:486:4:INT_MUL_2:0" {miz|!(x:int).
    (int_mul:int->int->int) ((int_of_num:num->int)2) (x:int) =
    (int_add:int->int->int) (x:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_2);
|miz});;
let INT_MUL_AC = (Miz3_inline.theorem "@binding:int.ml:487:4:INT_MUL_AC:0" {miz|parameter n m p be int;
(int_mul:int->int->int) (m:int) (n:int) =
(int_mul:int->int->int) (n:int) (m:int) /\
(int_mul:int->int->int) ((int_mul:int->int->int) (m:int) (n:int))
(p:int) =
(int_mul:int->int->int) (m:int)
((int_mul:int->int->int) (n:int) (p:int)) /\
(int_mul:int->int->int) (m:int)
((int_mul:int->int->int) (n:int) (p:int)) =
(int_mul:int->int->int) (n:int)
((int_mul:int->int->int) (m:int) (p:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_AC);
|miz});;
let INT_MUL_ASSOC = (Miz3_inline.theorem "@binding:int.ml:488:4:INT_MUL_ASSOC:0" {miz|!(x:int) (y:int) (z:int).
    (int_mul:int->int->int) (x:int)
    ((int_mul:int->int->int) (y:int) (z:int)) =
    (int_mul:int->int->int) ((int_mul:int->int->int) (x:int) (y:int))
    (z:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_ASSOC);
|miz});;
let INT_MUL_LID = (Miz3_inline.theorem "@binding:int.ml:489:4:INT_MUL_LID:0" {miz|!(x:int).
    (int_mul:int->int->int) ((int_of_num:num->int)1) (x:int) = (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_LID);
|miz});;
let INT_MUL_LNEG = (Miz3_inline.theorem "@binding:int.ml:490:4:INT_MUL_LNEG:0" {miz|!(x:int) (y:int).
    (int_mul:int->int->int) ((int_neg:int->int) (x:int)) (y:int) =
    (int_neg:int->int) ((int_mul:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_LNEG);
|miz});;
let INT_MUL_LZERO = (Miz3_inline.theorem "@binding:int.ml:491:4:INT_MUL_LZERO:0" {miz|!(x:int).
    (int_mul:int->int->int) ((int_of_num:num->int)0) (x:int) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_LZERO);
|miz});;
let INT_MUL_POS_LE = (Miz3_inline.theorem "@binding:int.ml:492:4:INT_MUL_POS_LE:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_mul:int->int->int) (x:int) (y:int)) =
    ((x:int) = (int_of_num:num->int)0 \/
     (y:int) = (int_of_num:num->int)0 \/
     (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
     (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int) \/
     (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0) /\
     (int_lt:int->int->bool) (y:int) ((int_of_num:num->int)0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_POS_LE);
|miz});;
let INT_MUL_POS_LT = (Miz3_inline.theorem "@binding:int.ml:493:4:INT_MUL_POS_LT:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_mul:int->int->int) (x:int) (y:int)) =
    ((int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
     (int_lt:int->int->bool) ((int_of_num:num->int)0) (y:int) \/
     (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0) /\
     (int_lt:int->int->bool) (y:int) ((int_of_num:num->int)0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_POS_LT);
|miz});;
let INT_MUL_RID = (Miz3_inline.theorem "@binding:int.ml:494:4:INT_MUL_RID:0" {miz|!(x:int).
    (int_mul:int->int->int) (x:int) ((int_of_num:num->int)1) = (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_RID);
|miz});;
let INT_MUL_RNEG = (Miz3_inline.theorem "@binding:int.ml:495:4:INT_MUL_RNEG:0" {miz|!(x:int) (y:int).
    (int_mul:int->int->int) (x:int) ((int_neg:int->int) (y:int)) =
    (int_neg:int->int) ((int_mul:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_RNEG);
|miz});;
let INT_MUL_RZERO = (Miz3_inline.theorem "@binding:int.ml:496:4:INT_MUL_RZERO:0" {miz|!(x:int).
    (int_mul:int->int->int) (x:int) ((int_of_num:num->int)0) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_RZERO);
|miz});;
let INT_MUL_SYM = (Miz3_inline.theorem "@binding:int.ml:497:4:INT_MUL_SYM:0" {miz|!(x:int) (y:int).
    (int_mul:int->int->int) (x:int) (y:int) =
    (int_mul:int->int->int) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_MUL_SYM);
|miz});;
let INT_NEG_0 = (Miz3_inline.theorem "@binding:int.ml:498:4:INT_NEG_0:0" {miz|(int_neg:int->int) ((int_of_num:num->int)0) = (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_0);
|miz});;
let INT_NEG_ADD = (Miz3_inline.theorem "@binding:int.ml:499:4:INT_NEG_ADD:0" {miz|!(x:int) (y:int).
    (int_neg:int->int) ((int_add:int->int->int) (x:int) (y:int)) =
    (int_add:int->int->int) ((int_neg:int->int) (x:int))
    ((int_neg:int->int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_ADD);
|miz});;
let INT_NEG_EQ = (Miz3_inline.theorem "@binding:int.ml:500:4:INT_NEG_EQ:0" {miz|!(x:int) (y:int).
    ((int_neg:int->int) (x:int) = (y:int)) =
    (x:int) =
    (int_neg:int->int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_EQ);
|miz});;
let INT_NEG_EQ_0 = (Miz3_inline.theorem "@binding:int.ml:501:4:INT_NEG_EQ_0:0" {miz|!(x:int).
    ((int_neg:int->int) (x:int) = (int_of_num:num->int)0) =
    (x:int) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_EQ_0);
|miz});;
let INT_NEG_GE0 = (Miz3_inline.theorem "@binding:int.ml:502:4:INT_NEG_GE0:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_neg:int->int) (x:int)) =
    (int_le:int->int->bool) (x:int) ((int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_GE0);
|miz});;
let INT_NEG_GT0 = (Miz3_inline.theorem "@binding:int.ml:503:4:INT_NEG_GT0:0" {miz|!(x:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_neg:int->int) (x:int)) =
    (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_GT0);
|miz});;
let INT_NEG_LE0 = (Miz3_inline.theorem "@binding:int.ml:504:4:INT_NEG_LE0:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_neg:int->int) (x:int))
    ((int_of_num:num->int)0) =
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_LE0);
|miz});;
let INT_NEG_LMUL = (Miz3_inline.theorem "@binding:int.ml:505:4:INT_NEG_LMUL:0" {miz|!(x:int) (y:int).
    (int_neg:int->int) ((int_mul:int->int->int) (x:int) (y:int)) =
    (int_mul:int->int->int) ((int_neg:int->int) (x:int)) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_LMUL);
|miz});;
let INT_NEG_LT0 = (Miz3_inline.theorem "@binding:int.ml:506:4:INT_NEG_LT0:0" {miz|!(x:int).
    (int_lt:int->int->bool) ((int_neg:int->int) (x:int))
    ((int_of_num:num->int)0) =
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_LT0);
|miz});;
let INT_NEG_MINUS1 = (Miz3_inline.theorem "@binding:int.ml:507:4:INT_NEG_MINUS1:0" {miz|!(x:int).
    (int_neg:int->int) (x:int) =
    (int_mul:int->int->int)
    ((int_neg:int->int) ((int_of_num:num->int)1))
    (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_MINUS1);
|miz});;
let INT_NEG_MUL2 = (Miz3_inline.theorem "@binding:int.ml:508:4:INT_NEG_MUL2:0" {miz|!(x:int) (y:int).
    (int_mul:int->int->int) ((int_neg:int->int) (x:int))
    ((int_neg:int->int) (y:int)) =
    (int_mul:int->int->int) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_MUL2);
|miz});;
let INT_NEG_NEG = (Miz3_inline.theorem "@binding:int.ml:509:4:INT_NEG_NEG:0" {miz|!(x:int). (int_neg:int->int) ((int_neg:int->int) (x:int)) = (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_NEG);
|miz});;
let INT_NEG_RMUL = (Miz3_inline.theorem "@binding:int.ml:510:4:INT_NEG_RMUL:0" {miz|!(x:int) (y:int).
    (int_neg:int->int) ((int_mul:int->int->int) (x:int) (y:int)) =
    (int_mul:int->int->int) (x:int) ((int_neg:int->int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_RMUL);
|miz});;
let INT_NEG_SUB = (Miz3_inline.theorem "@binding:int.ml:511:4:INT_NEG_SUB:0" {miz|!(x:int) (y:int).
    (int_neg:int->int) ((int_sub:int->int->int) (x:int) (y:int)) =
    (int_sub:int->int->int) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NEG_SUB);
|miz});;
let INT_NOT_EQ = (Miz3_inline.theorem "@binding:int.ml:512:4:INT_NOT_EQ:0" {miz|!(x:int) (y:int).
    ~((x:int) = (y:int)) =
    ((int_lt:int->int->bool) (x:int) (y:int) \/
     (int_lt:int->int->bool) (y:int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NOT_EQ);
|miz});;
let INT_NOT_LE = (Miz3_inline.theorem "@binding:int.ml:513:4:INT_NOT_LE:0" {miz|!(x:int) (y:int).
    ~(int_le:int->int->bool) (x:int) (y:int) =
    (int_lt:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NOT_LE);
|miz});;
let INT_NOT_LT = (Miz3_inline.theorem "@binding:int.ml:514:4:INT_NOT_LT:0" {miz|!(x:int) (y:int).
    ~(int_lt:int->int->bool) (x:int) (y:int) =
    (int_le:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_NOT_LT);
|miz});;
let INT_OF_NUM_ADD = (Miz3_inline.theorem "@binding:int.ml:515:4:INT_OF_NUM_ADD:0" {miz|!(m:num) (n:num).
    (int_add:int->int->int) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    (int_of_num:num->int)((m:num) + (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_ADD);
|miz});;
let INT_OF_NUM_CLAUSES = (Miz3_inline.theorem "@binding:int.ml:516:4:INT_OF_NUM_CLAUSES:0" {miz|(!(m:num) (n:num).
     ((int_of_num:num->int)(m:num) = (int_of_num:num->int)(n:num)) =
     (m:num) =
     (n:num)) /\
(!(m:num) (n:num).
     (int_ge:int->int->bool) ((int_of_num:num->int)(m:num))
     ((int_of_num:num->int)(n:num)) =
     ((m:num) >= (n:num))) /\
(!(m:num) (n:num).
     (int_gt:int->int->bool) ((int_of_num:num->int)(m:num))
     ((int_of_num:num->int)(n:num)) =
     ((m:num) > (n:num))) /\
(!(m:num) (n:num).
     (int_le:int->int->bool) ((int_of_num:num->int)(m:num))
     ((int_of_num:num->int)(n:num)) =
     ((m:num) <= (n:num))) /\
(!(m:num) (n:num).
     (int_lt:int->int->bool) ((int_of_num:num->int)(m:num))
     ((int_of_num:num->int)(n:num)) =
     ((m:num) < (n:num))) /\
(!(m:num) (n:num).
     (int_max:int->int->int) ((int_of_num:num->int)(m:num))
     ((int_of_num:num->int)(n:num)) =
     (int_of_num:num->int)((MAX:num->num->num) (m:num) (n:num))) /\
(!(m:num) (n:num).
     (int_min:int->int->int) ((int_of_num:num->int)(m:num))
     ((int_of_num:num->int)(n:num)) =
     (int_of_num:num->int)((MIN:num->num->num) (m:num) (n:num))) /\
(!(m:num) (n:num).
     (int_add:int->int->int) ((int_of_num:num->int)(m:num))
     ((int_of_num:num->int)(n:num)) =
     (int_of_num:num->int)((m:num) + (n:num))) /\
(!(m:num) (n:num).
     (int_mul:int->int->int) ((int_of_num:num->int)(m:num))
     ((int_of_num:num->int)(n:num)) =
     (int_of_num:num->int)((m:num) * (n:num))) /\
(!(x:num) (n:num).
     (int_pow:int->num->int) ((int_of_num:num->int)(x:num)) (n:num) =
     (int_of_num:num->int)((x:num) EXP (n:num))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_CLAUSES);
|miz});;
let INT_OF_NUM_EQ = (Miz3_inline.theorem "@binding:int.ml:517:4:INT_OF_NUM_EQ:0" {miz|!(m:num) (n:num).
    ((int_of_num:num->int)(m:num) = (int_of_num:num->int)(n:num)) =
    (m:num) =
    (n:num) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_EQ);
|miz});;
let INT_OF_NUM_GE = (Miz3_inline.theorem "@binding:int.ml:518:4:INT_OF_NUM_GE:0" {miz|!(m:num) (n:num).
    (int_ge:int->int->bool) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    ((m:num) >= (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_GE);
|miz});;
let INT_OF_NUM_GT = (Miz3_inline.theorem "@binding:int.ml:519:4:INT_OF_NUM_GT:0" {miz|!(m:num) (n:num).
    (int_gt:int->int->bool) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    ((m:num) > (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_GT);
|miz});;
let INT_OF_NUM_LE = (Miz3_inline.theorem "@binding:int.ml:520:4:INT_OF_NUM_LE:0" {miz|!(m:num) (n:num).
    (int_le:int->int->bool) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    ((m:num) <= (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_LE);
|miz});;
let INT_OF_NUM_LT = (Miz3_inline.theorem "@binding:int.ml:521:4:INT_OF_NUM_LT:0" {miz|!(m:num) (n:num).
    (int_lt:int->int->bool) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    ((m:num) < (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_LT);
|miz});;
let INT_OF_NUM_MAX = (Miz3_inline.theorem "@binding:int.ml:522:4:INT_OF_NUM_MAX:0" {miz|!(m:num) (n:num).
    (int_max:int->int->int) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    (int_of_num:num->int)((MAX:num->num->num) (m:num) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_MAX);
|miz});;
let INT_OF_NUM_MIN = (Miz3_inline.theorem "@binding:int.ml:523:4:INT_OF_NUM_MIN:0" {miz|!(m:num) (n:num).
    (int_min:int->int->int) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    (int_of_num:num->int)((MIN:num->num->num) (m:num) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_MIN);
|miz});;
let INT_OF_NUM_MOD = (Miz3_inline.theorem "@binding:int.ml:524:4:INT_OF_NUM_MOD:0" {miz|!(m:num) (n:num).
    (int_of_num:num->int)((m:num) MOD (n:num)) =
    (int_sub:int->int->int) ((int_of_num:num->int)(m:num))
    ((int_mul:int->int->int)
     ((int_of_num:num->int)((m:num) DIV (n:num)))
    ((int_of_num:num->int)(n:num))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_MOD);
|miz});;
let INT_OF_NUM_MUL = (Miz3_inline.theorem "@binding:int.ml:525:4:INT_OF_NUM_MUL:0" {miz|!(m:num) (n:num).
    (int_mul:int->int->int) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    (int_of_num:num->int)((m:num) * (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_MUL);
|miz});;
let INT_OF_NUM_POW = (Miz3_inline.theorem "@binding:int.ml:526:4:INT_OF_NUM_POW:0" {miz|!(x:num) (n:num).
    (int_pow:int->num->int) ((int_of_num:num->int)(x:num)) (n:num) =
    (int_of_num:num->int)((x:num) EXP (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_POW);
|miz});;
let INT_OF_NUM_SUB = (Miz3_inline.theorem "@binding:int.ml:527:4:INT_OF_NUM_SUB:0" {miz|!(m:num) (n:num).
    (m:num) <= (n:num)
    ==> (int_sub:int->int->int) ((int_of_num:num->int)(n:num))
        ((int_of_num:num->int)(m:num)) =
        (int_of_num:num->int)((n:num) - (m:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_SUB);
|miz});;
let INT_OF_NUM_SUB_CASES = (Miz3_inline.theorem "@binding:int.ml:528:4:INT_OF_NUM_SUB_CASES:0" {miz|!(m:num) (n:num).
    (int_sub:int->int->int) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num)) =
    (if (n:num) <= (m:num)
     then (int_of_num:num->int)((m:num) - (n:num))
     else (int_neg:int->int) ((int_of_num:num->int)((n:num) - (m:num)))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_SUB_CASES);
|miz});;
let INT_OF_NUM_SUC = (Miz3_inline.theorem "@binding:int.ml:529:4:INT_OF_NUM_SUC:0" {miz|!(n:num).
    (int_add:int->int->int) ((int_of_num:num->int)(n:num))
    ((int_of_num:num->int)1) =
    (int_of_num:num->int)((SUC:num->num) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_SUC);
|miz});;
let INT_POS = (Miz3_inline.theorem "@binding:int.ml:530:4:INT_POS:0" {miz|!(n:num).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_of_num:num->int)(n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POS);
|miz});;
let INT_POS_EQ_SQUARE = (Miz3_inline.theorem "@binding:int.ml:531:4:INT_POS_EQ_SQUARE:0" {miz|!(x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) =
    (?(y:real).
         (real_pow:real->num->real) (y:real) 2 =
         (real_of_int:int->real) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POS_EQ_SQUARE);
|miz});;
let INT_POS_NZ = (Miz3_inline.theorem "@binding:int.ml:532:4:INT_POS_NZ:0" {miz|!(x:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int)
    ==> ~((x:int) = (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_LT_IMP_NZ);
|miz});;
let INT_POW2_ABS = (Miz3_inline.theorem "@binding:int.ml:533:4:INT_POW2_ABS:0" {miz|!(x:int).
    (int_pow:int->num->int) ((int_abs:int->int) (x:int)) 2 =
    (int_pow:int->num->int) (x:int) 2 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW2_ABS);
|miz});;
let INT_POW_1 = (Miz3_inline.theorem "@binding:int.ml:534:4:INT_POW_1:0" {miz|!(x:int). (int_pow:int->num->int) (x:int) 1 = (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_1);
|miz});;
let INT_POW_1_LE = (Miz3_inline.theorem "@binding:int.ml:535:4:INT_POW_1_LE:0" {miz|!(n:num) (x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) (x:int) ((int_of_num:num->int)1)
    ==> (int_le:int->int->bool)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_of_num:num->int)1) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_1_LE);
|miz});;
let INT_POW_1_LT = (Miz3_inline.theorem "@binding:int.ml:536:4:INT_POW_1_LT:0" {miz|!(n:num) (x:int).
    ~((n:num) = 0) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)1)
    ==> (int_lt:int->int->bool)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_of_num:num->int)1) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_1_LT);
|miz});;
let INT_POW_2 = (Miz3_inline.theorem "@binding:int.ml:537:4:INT_POW_2:0" {miz|!(x:int).
    (int_pow:int->num->int) (x:int) 2 =
    (int_mul:int->int->int) (x:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_2);
|miz});;
let INT_POW_ADD = (Miz3_inline.theorem "@binding:int.ml:538:4:INT_POW_ADD:0" {miz|!(x:int) (m:num) (n:num).
    (int_pow:int->num->int) (x:int) ((m:num) + (n:num)) =
    (int_mul:int->int->int) ((int_pow:int->num->int) (x:int) (m:num))
    ((int_pow:int->num->int) (x:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_ADD);
|miz});;
let INT_POW_EQ = (Miz3_inline.theorem "@binding:int.ml:539:4:INT_POW_EQ:0" {miz|!(n:num) (x:int) (y:int).
    ~((n:num) = 0) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
    (int_pow:int->num->int) (x:int) (n:num) =
    (int_pow:int->num->int) (y:int) (n:num)
    ==> (x:int) = (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_EQ);
|miz});;
let INT_POW_EQ_0 = (Miz3_inline.theorem "@binding:int.ml:540:4:INT_POW_EQ_0:0" {miz|!(x:int) (n:num).
    ((int_pow:int->num->int) (x:int) (n:num) = (int_of_num:num->int)0) =
    ((x:int) = (int_of_num:num->int)0 /\ ~((n:num) = 0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_EQ_0);
|miz});;
let INT_POW_EQ_1 = (Miz3_inline.theorem "@binding:int.ml:541:4:INT_POW_EQ_1:0" {miz|!(x:int) (n:num).
    ((int_pow:int->num->int) (x:int) (n:num) = (int_of_num:num->int)1) =
    ((int_abs:int->int) (x:int) = (int_of_num:num->int)1 /\
     ((int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0)
      ==> (EVEN:num->bool) (n:num)) \/
     (n:num) = 0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_EQ_1);
|miz});;
let INT_POW_EQ_1_IMP = (Miz3_inline.theorem "@binding:int.ml:542:4:INT_POW_EQ_1_IMP:0" {miz|!(x:int) (n:num).
    ~((n:num) = 0) /\
    (int_pow:int->num->int) (x:int) (n:num) = (int_of_num:num->int)1
    ==> (int_abs:int->int) (x:int) = (int_of_num:num->int)1 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_EQ_1_IMP);
|miz});;
let INT_POW_EQ_ABS = (Miz3_inline.theorem "@binding:int.ml:543:4:INT_POW_EQ_ABS:0" {miz|!(n:num) (x:int) (y:int).
    ~((n:num) = 0) /\
    (int_pow:int->num->int) (x:int) (n:num) =
    (int_pow:int->num->int) (y:int) (n:num)
    ==> (int_abs:int->int) (x:int) = (int_abs:int->int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_EQ_ABS);
|miz});;
let INT_POW_EQ_EQ = (Miz3_inline.theorem "@binding:int.ml:544:4:INT_POW_EQ_EQ:0" {miz|!(n:num) (x:int) (y:int).
    ((int_pow:int->num->int) (x:int) (n:num) =
     (int_pow:int->num->int) (y:int) (n:num)) =
    (if (EVEN:num->bool) (n:num)
     then (n:num) = 0 \/
          (int_abs:int->int) (x:int) = (int_abs:int->int) (y:int)
     else (x:int) = (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_EQ_EQ);
|miz});;
let INT_POW_EQ_ODD = (Miz3_inline.theorem "@binding:int.ml:545:4:INT_POW_EQ_ODD:0" {miz|!(n:num) (x:int) (y:int).
    (ODD:num->bool) (n:num) /\
    (int_pow:int->num->int) (x:int) (n:num) =
    (int_pow:int->num->int) (y:int) (n:num)
    ==> (x:int) = (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_EQ_ODD);
|miz});;
let INT_POW_EQ_ODD_EQ = (Miz3_inline.theorem "@binding:int.ml:546:4:INT_POW_EQ_ODD_EQ:0" {miz|!(n:num) (x:int) (y:int).
    (ODD:num->bool) (n:num)
    ==> ((int_pow:int->num->int) (x:int) (n:num) =
         (int_pow:int->num->int) (y:int) (n:num)) =
        (x:int) =
        (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_EQ_ODD_EQ);
|miz});;
let INT_POW_LBOUND = (Miz3_inline.theorem "@binding:int.ml:547:4:INT_POW_LBOUND:0" {miz|!(x:int) (n:num).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
    ==> (int_le:int->int->bool)
        ((int_add:int->int->int) ((int_of_num:num->int)1)
        ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
        (x:int)))
        ((int_pow:int->num->int)
         ((int_add:int->int->int) ((int_of_num:num->int)1) (x:int))
        (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LBOUND);
|miz});;
let INT_POW_LE = (Miz3_inline.theorem "@binding:int.ml:548:4:INT_POW_LE:0" {miz|!(x:int) (n:num).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_pow:int->num->int) (x:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LE);
|miz});;
let INT_POW_LE2 = (Miz3_inline.theorem "@binding:int.ml:549:4:INT_POW_LE2:0" {miz|!(n:num) (x:int) (y:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_le:int->int->bool) (x:int) (y:int)
    ==> (int_le:int->int->bool)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_pow:int->num->int) (y:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LE2);
|miz});;
let INT_POW_LE2_ODD = (Miz3_inline.theorem "@binding:int.ml:550:4:INT_POW_LE2_ODD:0" {miz|!(n:num) (x:int) (y:int).
    (int_le:int->int->bool) (x:int) (y:int) /\ (ODD:num->bool) (n:num)
    ==> (int_le:int->int->bool)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_pow:int->num->int) (y:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LE2_ODD);
|miz});;
let INT_POW_LE2_ODD_EQ = (Miz3_inline.theorem "@binding:int.ml:551:4:INT_POW_LE2_ODD_EQ:0" {miz|!(n:num) (x:int) (y:int).
    (ODD:num->bool) (n:num)
    ==> (int_le:int->int->bool)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_pow:int->num->int) (y:int) (n:num)) =
        (int_le:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LE2_ODD_EQ);
|miz});;
let INT_POW_LE2_REV = (Miz3_inline.theorem "@binding:int.ml:552:4:INT_POW_LE2_REV:0" {miz|!(n:num) (x:int) (y:int).
    ~((n:num) = 0) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
    (int_le:int->int->bool) ((int_pow:int->num->int) (x:int) (n:num))
    ((int_pow:int->num->int) (y:int) (n:num))
    ==> (int_le:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LE2_REV);
|miz});;
let INT_POW_LE_1 = (Miz3_inline.theorem "@binding:int.ml:553:4:INT_POW_LE_1:0" {miz|!(n:num) (x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)1) (x:int)
    ==> (int_le:int->int->bool) ((int_of_num:num->int)1)
        ((int_pow:int->num->int) (x:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LE_1);
|miz});;
let INT_POW_LT = (Miz3_inline.theorem "@binding:int.ml:554:4:INT_POW_LT:0" {miz|!(x:int) (n:num).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_pow:int->num->int) (x:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LT);
|miz});;
let INT_POW_LT2 = (Miz3_inline.theorem "@binding:int.ml:555:4:INT_POW_LT2:0" {miz|!(n:num) (x:int) (y:int).
    ~((n:num) = 0) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int) /\
    (int_lt:int->int->bool) (x:int) (y:int)
    ==> (int_lt:int->int->bool)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_pow:int->num->int) (y:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LT2);
|miz});;
let INT_POW_LT2_ODD = (Miz3_inline.theorem "@binding:int.ml:556:4:INT_POW_LT2_ODD:0" {miz|!(n:num) (x:int) (y:int).
    (int_lt:int->int->bool) (x:int) (y:int) /\ (ODD:num->bool) (n:num)
    ==> (int_lt:int->int->bool)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_pow:int->num->int) (y:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LT2_ODD);
|miz});;
let INT_POW_LT2_ODD_EQ = (Miz3_inline.theorem "@binding:int.ml:557:4:INT_POW_LT2_ODD_EQ:0" {miz|!(n:num) (x:int) (y:int).
    (ODD:num->bool) (n:num)
    ==> (int_lt:int->int->bool)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_pow:int->num->int) (y:int) (n:num)) =
        (int_lt:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LT2_ODD_EQ);
|miz});;
let INT_POW_LT2_REV = (Miz3_inline.theorem "@binding:int.ml:558:4:INT_POW_LT2_REV:0" {miz|!(n:num) (x:int) (y:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (y:int) /\
    (int_lt:int->int->bool) ((int_pow:int->num->int) (x:int) (n:num))
    ((int_pow:int->num->int) (y:int) (n:num))
    ==> (int_lt:int->int->bool) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LT2_REV);
|miz});;
let INT_POW_LT_1 = (Miz3_inline.theorem "@binding:int.ml:559:4:INT_POW_LT_1:0" {miz|!(n:num) (x:int).
    ~((n:num) = 0) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)1) (x:int)
    ==> (int_lt:int->int->bool) ((int_of_num:num->int)1)
        ((int_pow:int->num->int) (x:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_LT_1);
|miz});;
let INT_POW_MONO = (Miz3_inline.theorem "@binding:int.ml:560:4:INT_POW_MONO:0" {miz|!(m:num) (n:num) (x:int).
    (int_le:int->int->bool) ((int_of_num:num->int)1) (x:int) /\
    (m:num) <= (n:num)
    ==> (int_le:int->int->bool)
        ((int_pow:int->num->int) (x:int) (m:num))
        ((int_pow:int->num->int) (x:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_MONO);
|miz});;
let INT_POW_MONO_LT = (Miz3_inline.theorem "@binding:int.ml:561:4:INT_POW_MONO_LT:0" {miz|!(m:num) (n:num) (x:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)1) (x:int) /\
    (m:num) < (n:num)
    ==> (int_lt:int->int->bool)
        ((int_pow:int->num->int) (x:int) (m:num))
        ((int_pow:int->num->int) (x:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_MONO_LT);
|miz});;
let INT_POW_MUL = (Miz3_inline.theorem "@binding:int.ml:562:4:INT_POW_MUL:0" {miz|!(x:int) (y:int) (n:num).
    (int_pow:int->num->int) ((int_mul:int->int->int) (x:int) (y:int))
    (n:num) =
    (int_mul:int->int->int) ((int_pow:int->num->int) (x:int) (n:num))
    ((int_pow:int->num->int) (y:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_MUL);
|miz});;
let INT_POW_NEG = (Miz3_inline.theorem "@binding:int.ml:563:4:INT_POW_NEG:0" {miz|!(x:int) (n:num).
    (int_pow:int->num->int) ((int_neg:int->int) (x:int)) (n:num) =
    (if (EVEN:num->bool) (n:num)
     then (int_pow:int->num->int) (x:int) (n:num)
     else (int_neg:int->int) ((int_pow:int->num->int) (x:int) (n:num))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_NEG);
|miz});;
let INT_POW_NZ = (Miz3_inline.theorem "@binding:int.ml:564:4:INT_POW_NZ:0" {miz|!(x:int) (n:num).
    ~((x:int) = (int_of_num:num->int)0)
    ==> ~((int_pow:int->num->int) (x:int) (n:num) =
          (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_NZ);
|miz});;
let INT_POW_ONE = (Miz3_inline.theorem "@binding:int.ml:565:4:INT_POW_ONE:0" {miz|!(n:num).
    (int_pow:int->num->int) ((int_of_num:num->int)1) (n:num) =
    (int_of_num:num->int)1 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_ONE);
|miz});;
let INT_POW_POW = (Miz3_inline.theorem "@binding:int.ml:566:4:INT_POW_POW:0" {miz|!(x:int) (m:num) (n:num).
    (int_pow:int->num->int) ((int_pow:int->num->int) (x:int) (m:num))
    (n:num) =
    (int_pow:int->num->int) (x:int) ((m:num) * (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_POW);
|miz});;
let INT_POW_ZERO = (Miz3_inline.theorem "@binding:int.ml:567:4:INT_POW_ZERO:0" {miz|!(n:num).
    (int_pow:int->num->int) ((int_of_num:num->int)0) (n:num) =
    (if (n:num) = 0
     then (int_of_num:num->int)1
     else (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_ZERO);
|miz});;
let INT_RNEG_UNIQ = (Miz3_inline.theorem "@binding:int.ml:568:4:INT_RNEG_UNIQ:0" {miz|!(x:int) (y:int).
    ((int_add:int->int->int) (x:int) (y:int) = (int_of_num:num->int)0) =
    (y:int) =
    (int_neg:int->int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_RNEG_UNIQ);
|miz});;
let INT_SGN = (Miz3_inline.theorem "@binding:int.ml:569:4:INT_SGN:0" {miz|!(x:int).
    (int_sgn:int->int) (x:int) =
    (if (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int)
     then (int_of_num:num->int)1
     else if (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0)
          then (int_neg:int->int) ((int_of_num:num->int)1)
          else (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM real_sgn);
|miz});;
let INT_SGNS_EQ = (Miz3_inline.theorem "@binding:int.ml:570:4:INT_SGNS_EQ:0" {miz|!(x:int) (y:int).
    ((int_sgn:int->int) (x:int) = (int_sgn:int->int) (y:int)) =
    (((x:int) = (int_of_num:num->int)0) =
     (y:int) =
     (int_of_num:num->int)0 /\
     (int_gt:int->int->bool) (x:int) ((int_of_num:num->int)0) =
     (int_gt:int->int->bool) (y:int) ((int_of_num:num->int)0) /\
     (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0) =
     (int_lt:int->int->bool) (y:int) ((int_of_num:num->int)0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGNS_EQ);
|miz});;
let INT_SGNS_EQ_ALT = (Miz3_inline.theorem "@binding:int.ml:571:4:INT_SGNS_EQ_ALT:0" {miz|!(x:int) (y:int).
    ((int_sgn:int->int) (x:int) = (int_sgn:int->int) (y:int)) =
    (((x:int) = (int_of_num:num->int)0
      ==> (y:int) = (int_of_num:num->int)0) /\
     ((int_gt:int->int->bool) (x:int) ((int_of_num:num->int)0)
      ==> (int_gt:int->int->bool) (y:int) ((int_of_num:num->int)0)) /\
     ((int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0)
      ==> (int_lt:int->int->bool) (y:int) ((int_of_num:num->int)0))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGNS_EQ_ALT);
|miz});;
let INT_SGN_0 = (Miz3_inline.theorem "@binding:int.ml:572:4:INT_SGN_0:0" {miz|(int_sgn:int->int) ((int_of_num:num->int)0) = (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_0);
|miz});;
let INT_SGN_ABS = (Miz3_inline.theorem "@binding:int.ml:573:4:INT_SGN_ABS:0" {miz|!(x:int).
    (int_mul:int->int->int) ((int_sgn:int->int) (x:int))
    ((int_abs:int->int) (x:int)) =
    (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_ABS);
|miz});;
let INT_SGN_ABS_ALT = (Miz3_inline.theorem "@binding:int.ml:574:4:INT_SGN_ABS_ALT:0" {miz|!(x:int).
    (int_mul:int->int->int) ((int_sgn:int->int) (x:int)) (x:int) =
    (int_abs:int->int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_ABS_ALT);
|miz});;
let INT_SGN_CASES = (Miz3_inline.theorem "@binding:int.ml:575:4:INT_SGN_CASES:0" {miz|!(x:int).
    (int_sgn:int->int) (x:int) = (int_of_num:num->int)0 \/
    (int_sgn:int->int) (x:int) = (int_of_num:num->int)1 \/
    (int_sgn:int->int) (x:int) =
    (int_neg:int->int) ((int_of_num:num->int)1) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_CASES);
|miz});;
let INT_SGN_EQ = (Miz3_inline.theorem "@binding:int.ml:576:4:INT_SGN_EQ:0" {miz|(!(x:int).
     ((int_sgn:int->int) (x:int) = (int_of_num:num->int)0) =
     (x:int) =
     (int_of_num:num->int)0) /\
(!(x:int).
     ((int_sgn:int->int) (x:int) = (int_of_num:num->int)1) =
     (int_gt:int->int->bool) (x:int) ((int_of_num:num->int)0)) /\
(!(x:int).
     ((int_sgn:int->int) (x:int) =
      (int_neg:int->int) ((int_of_num:num->int)1)) =
     (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_EQ);
|miz});;
let INT_SGN_EQ_INEQ = (Miz3_inline.theorem "@binding:int.ml:577:4:INT_SGN_EQ_INEQ:0" {miz|!(x:int) (y:int).
    ((int_sgn:int->int) (x:int) = (int_sgn:int->int) (y:int)) =
    ((x:int) = (y:int) \/
     (int_lt:int->int->bool)
     ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int)))
     ((int_max:int->int->int) ((int_abs:int->int) (x:int))
     ((int_abs:int->int) (y:int)))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_EQ_INEQ);
|miz});;
let INT_SGN_INEQS = (Miz3_inline.theorem "@binding:int.ml:578:4:INT_SGN_INEQS:0" {miz|(!(x:int).
     (int_le:int->int->bool) ((int_of_num:num->int)0)
     ((int_sgn:int->int) (x:int)) =
     (int_le:int->int->bool) ((int_of_num:num->int)0) (x:int)) /\
(!(x:int).
     (int_lt:int->int->bool) ((int_of_num:num->int)0)
     ((int_sgn:int->int) (x:int)) =
     (int_lt:int->int->bool) ((int_of_num:num->int)0) (x:int)) /\
(!(x:int).
     (int_ge:int->int->bool) ((int_of_num:num->int)0)
     ((int_sgn:int->int) (x:int)) =
     (int_ge:int->int->bool) ((int_of_num:num->int)0) (x:int)) /\
(!(x:int).
     (int_gt:int->int->bool) ((int_of_num:num->int)0)
     ((int_sgn:int->int) (x:int)) =
     (int_gt:int->int->bool) ((int_of_num:num->int)0) (x:int)) /\
(!(x:int).
     ((int_of_num:num->int)0 = (int_sgn:int->int) (x:int)) =
     (int_of_num:num->int)0 =
     (x:int)) /\
(!(x:int).
     (int_le:int->int->bool) ((int_sgn:int->int) (x:int))
     ((int_of_num:num->int)0) =
     (int_le:int->int->bool) (x:int) ((int_of_num:num->int)0)) /\
(!(x:int).
     (int_lt:int->int->bool) ((int_sgn:int->int) (x:int))
     ((int_of_num:num->int)0) =
     (int_lt:int->int->bool) (x:int) ((int_of_num:num->int)0)) /\
(!(x:int).
     (int_ge:int->int->bool) ((int_sgn:int->int) (x:int))
     ((int_of_num:num->int)0) =
     (int_ge:int->int->bool) (x:int) ((int_of_num:num->int)0)) /\
(!(x:int).
     (int_gt:int->int->bool) ((int_sgn:int->int) (x:int))
     ((int_of_num:num->int)0) =
     (int_gt:int->int->bool) (x:int) ((int_of_num:num->int)0)) /\
(!(x:int).
     ((int_sgn:int->int) (x:int) = (int_of_num:num->int)0) =
     (x:int) =
     (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_INEQS);
|miz});;
let INT_SGN_INT_SGN = (Miz3_inline.theorem "@binding:int.ml:579:4:INT_SGN_INT_SGN:0" {miz|!(x:int).
    (int_sgn:int->int) ((int_sgn:int->int) (x:int)) =
    (int_sgn:int->int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_REAL_SGN);
|miz});;
let INT_SGN_MUL = (Miz3_inline.theorem "@binding:int.ml:580:4:INT_SGN_MUL:0" {miz|!(x:int) (y:int).
    (int_sgn:int->int) ((int_mul:int->int->int) (x:int) (y:int)) =
    (int_mul:int->int->int) ((int_sgn:int->int) (x:int))
    ((int_sgn:int->int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_MUL);
|miz});;
let INT_SGN_NEG = (Miz3_inline.theorem "@binding:int.ml:581:4:INT_SGN_NEG:0" {miz|!(x:int).
    (int_sgn:int->int) ((int_neg:int->int) (x:int)) =
    (int_neg:int->int) ((int_sgn:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_NEG);
|miz});;
let INT_SGN_POW = (Miz3_inline.theorem "@binding:int.ml:582:4:INT_SGN_POW:0" {miz|!(x:int) (n:num).
    (int_sgn:int->int) ((int_pow:int->num->int) (x:int) (n:num)) =
    (int_pow:int->num->int) ((int_sgn:int->int) (x:int)) (n:num) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_POW);
|miz});;
let INT_SGN_POW_2 = (Miz3_inline.theorem "@binding:int.ml:583:4:INT_SGN_POW_2:0" {miz|!(x:int).
    (int_sgn:int->int) ((int_pow:int->num->int) (x:int) 2) =
    (int_sgn:int->int) ((int_abs:int->int) (x:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SGN_POW_2);
|miz});;
let INT_SOS_EQ_0 = (Miz3_inline.theorem "@binding:int.ml:584:4:INT_SOS_EQ_0:0" {miz|!(x:int) (y:int).
    ((int_add:int->int->int) ((int_pow:int->num->int) (x:int) 2)
     ((int_pow:int->num->int) (y:int) 2) =
     (int_of_num:num->int)0) =
    ((x:int) = (int_of_num:num->int)0 /\
     (y:int) = (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SOS_EQ_0);
|miz});;
let INT_SUB_0 = (Miz3_inline.theorem "@binding:int.ml:585:4:INT_SUB_0:0" {miz|!(x:int) (y:int).
    ((int_sub:int->int->int) (x:int) (y:int) = (int_of_num:num->int)0) =
    (x:int) =
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_0);
|miz});;
let INT_SUB_ABS = (Miz3_inline.theorem "@binding:int.ml:586:4:INT_SUB_ABS:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool)
    ((int_sub:int->int->int) ((int_abs:int->int) (x:int))
    ((int_abs:int->int) (y:int)))
    ((int_abs:int->int) ((int_sub:int->int->int) (x:int) (y:int))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_ABS);
|miz});;
let INT_SUB_ADD = (Miz3_inline.theorem "@binding:int.ml:587:4:INT_SUB_ADD:0" {miz|!(x:int) (y:int).
    (int_add:int->int->int) ((int_sub:int->int->int) (x:int) (y:int))
    (y:int) =
    (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_ADD);
|miz});;
let INT_SUB_ADD2 = (Miz3_inline.theorem "@binding:int.ml:588:4:INT_SUB_ADD2:0" {miz|!(x:int) (y:int).
    (int_add:int->int->int) (y:int)
    ((int_sub:int->int->int) (x:int) (y:int)) =
    (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_ADD2);
|miz});;
let INT_SUB_LDISTRIB = (Miz3_inline.theorem "@binding:int.ml:589:4:INT_SUB_LDISTRIB:0" {miz|!(x:int) (y:int) (z:int).
    (int_mul:int->int->int) (x:int)
    ((int_sub:int->int->int) (y:int) (z:int)) =
    (int_sub:int->int->int) ((int_mul:int->int->int) (x:int) (y:int))
    ((int_mul:int->int->int) (x:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_LDISTRIB);
|miz});;
let INT_SUB_LE = (Miz3_inline.theorem "@binding:int.ml:590:4:INT_SUB_LE:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_sub:int->int->int) (x:int) (y:int)) =
    (int_le:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_LE);
|miz});;
let INT_SUB_LNEG = (Miz3_inline.theorem "@binding:int.ml:591:4:INT_SUB_LNEG:0" {miz|!(x:int) (y:int).
    (int_sub:int->int->int) ((int_neg:int->int) (x:int)) (y:int) =
    (int_neg:int->int) ((int_add:int->int->int) (x:int) (y:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_LNEG);
|miz});;
let INT_SUB_LT = (Miz3_inline.theorem "@binding:int.ml:592:4:INT_SUB_LT:0" {miz|!(x:int) (y:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_sub:int->int->int) (x:int) (y:int)) =
    (int_lt:int->int->bool) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_LT);
|miz});;
let INT_SUB_LZERO = (Miz3_inline.theorem "@binding:int.ml:593:4:INT_SUB_LZERO:0" {miz|!(x:int).
    (int_sub:int->int->int) ((int_of_num:num->int)0) (x:int) =
    (int_neg:int->int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_LZERO);
|miz});;
let INT_SUB_NEG2 = (Miz3_inline.theorem "@binding:int.ml:594:4:INT_SUB_NEG2:0" {miz|!(x:int) (y:int).
    (int_sub:int->int->int) ((int_neg:int->int) (x:int))
    ((int_neg:int->int) (y:int)) =
    (int_sub:int->int->int) (y:int) (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_NEG2);
|miz});;
let INT_SUB_RDISTRIB = (Miz3_inline.theorem "@binding:int.ml:595:4:INT_SUB_RDISTRIB:0" {miz|!(x:int) (y:int) (z:int).
    (int_mul:int->int->int) ((int_sub:int->int->int) (x:int) (y:int))
    (z:int) =
    (int_sub:int->int->int) ((int_mul:int->int->int) (x:int) (z:int))
    ((int_mul:int->int->int) (y:int) (z:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_RDISTRIB);
|miz});;
let INT_SUB_REFL = (Miz3_inline.theorem "@binding:int.ml:596:4:INT_SUB_REFL:0" {miz|!(x:int).
    (int_sub:int->int->int) (x:int) (x:int) = (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_REFL);
|miz});;
let INT_SUB_RNEG = (Miz3_inline.theorem "@binding:int.ml:597:4:INT_SUB_RNEG:0" {miz|!(x:int) (y:int).
    (int_sub:int->int->int) (x:int) ((int_neg:int->int) (y:int)) =
    (int_add:int->int->int) (x:int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_RNEG);
|miz});;
let INT_SUB_RZERO = (Miz3_inline.theorem "@binding:int.ml:598:4:INT_SUB_RZERO:0" {miz|!(x:int).
    (int_sub:int->int->int) (x:int) ((int_of_num:num->int)0) = (x:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_RZERO);
|miz});;
let INT_SUB_SUB = (Miz3_inline.theorem "@binding:int.ml:599:4:INT_SUB_SUB:0" {miz|!(x:int) (y:int).
    (int_sub:int->int->int) ((int_sub:int->int->int) (x:int) (y:int))
    (x:int) =
    (int_neg:int->int) (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_SUB);
|miz});;
let INT_SUB_SUB2 = (Miz3_inline.theorem "@binding:int.ml:600:4:INT_SUB_SUB2:0" {miz|!(x:int) (y:int).
    (int_sub:int->int->int) (x:int)
    ((int_sub:int->int->int) (x:int) (y:int)) =
    (y:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_SUB2);
|miz});;
let INT_SUB_TRIANGLE = (Miz3_inline.theorem "@binding:int.ml:601:4:INT_SUB_TRIANGLE:0" {miz|!(a:int) (b:int) (c:int).
    (int_add:int->int->int) ((int_sub:int->int->int) (a:int) (b:int))
    ((int_sub:int->int->int) (b:int) (c:int)) =
    (int_sub:int->int->int) (a:int) (c:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_TRIANGLE);
|miz});;

let INT_WLOG_LE = Miz3_inline.prove
 (`(!x y:int. P x y <=> P y x) /\ (!x y. x <= y ==> P x y) ==> !x y. P x y`,
  ("@binding:int.ml:603:4:INT_WLOG_LE:0", {miz|parameter P be int->int->bool;
(forall x y. P x y <=> P y x) /\ (forall x y. x <= y ==> P x y)
==> (forall x y. P x y) by MESON_TAC [INT_LE_TOTAL];
|miz}));;

let INT_WLOG_LT = Miz3_inline.prove
 (`(!x:int. P x x) /\ (!x y. P x y <=> P y x) /\ (!x y. x < y ==> P x y)
   ==> !x y. P x y`,
  ("@binding:int.ml:607:4:INT_WLOG_LT:0", {miz|parameter P be int->int->bool;
(forall x. P x x) /\
(forall x y. P x y <=> P y x) /\
(forall x y. x < y ==> P x y)
==> (forall x y. P x y) by MESON_TAC [INT_LT_TOTAL];
|miz}));;

let INT_WLOG_LE_3 = Miz3_inline.prove
 (`!P. (!x y z. P x y z ==> P y x z /\ P x z y) /\
       (!x y z:int. x <= y /\ y <= z ==> P x y z)
       ==> !x y z. P x y z`,
  ("@binding:int.ml:612:4:INT_WLOG_LE_3:0", {miz|!(P:int->int->int->bool). ((forall x y z. P x y z ==> P y x z /\ P x z y) /\
(forall x y z. x <= y /\ y <= z ==> P x y z)
==> (forall x y z. P x y z)) by MESON_TAC [INT_LE_TOTAL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More useful "image" theorems.                                             *)
(* ------------------------------------------------------------------------- *)

let INT_FORALL_POS = Miz3_inline.prove
 (`!P. (!n. P(&n)) <=> (!i:int. &0 <= i ==> P(i))`,
  ("@binding:int.ml:622:4:INT_FORALL_POS:0", {miz|forall P. (forall n. P (&n)) <=> (forall i. (&0 :int) <= i ==> P i)
proof
  let P be int->bool;
  now [forward]
    assume forall n. P (&n) [hyp];
    thus forall i. &0 <= i ==> P i
    proof
      let i be int;
      now [first]
        let n be num;
        thus (&0 :int) <= &n ==> P (&n) by ASM_REWRITE_TAC [INT_LE_RNEG; INT_ADD_LID; INT_OF_NUM_LE; LE], hyp;
      end;
      now [second]
        let n be num;
        thus (&0 :int) <= -- &n ==> P (-- &n)
        proof
          P (-- &0) [sufficient2] by ASM_REWRITE_TAC [INT_NEG_0], hyp;
          n = 0 ==> P (-- &n) [sufficient] by DISCH_THEN SUBST1_TAC, hyp, sufficient2;
        qed by ASM_REWRITE_TAC [INT_LE_RNEG; INT_ADD_LID; INT_OF_NUM_LE; LE], hyp, sufficient;
      end;
    qed by DISJ_CASES_THEN (CHOOSE_THEN SUBST1_TAC)
      (SPEC `i:int` INT_IMAGE), hyp, first, second;
  end;
  now [backward]
    assume forall i. &0 <= i ==> P i [hyp2];
    thus forall n. P (&n)
    proof
      let n be num;
    qed by (FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [INT_OF_NUM_LE; LE_0]), hyp2;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let INT_EXISTS_POS = Miz3_inline.prove
 (`!P. (?n. P(&n)) <=> (?i:int. &0 <= i /\ P(i))`,
  ("@binding:int.ml:630:4:INT_EXISTS_POS:0", {miz|forall P. (exists n. P (&n)) <=> (exists i. (&0 :int) <= i /\ P i)
proof
  let P be int->bool;
  ~(exists n. P (&n)) <=> ~(exists i. &0 <= i /\ P i) [sufficient] by (REWRITE_TAC [NOT_EXISTS_THM; INT_FORALL_POS] THEN MESON_TAC []);
qed by GEN_REWRITE_TAC I [TAUT `(p <=> q) <=> (~p <=> ~q)`], sufficient;
|miz}));;

let INT_FORALL_ABS = Miz3_inline.prove
 (`!P. (!n. P(&n)) <=> (!x:int. P(abs x))`,
  ("@binding:int.ml:635:4:INT_FORALL_ABS:0", {miz|!(P:int->bool). ((forall n. P (&n)) <=> (forall x. P (abs x))) by (REWRITE_TAC [INT_FORALL_POS] THEN MESON_TAC [INT_ABS_POS; INT_ABS_REFL]);
|miz}));;

let INT_EXISTS_ABS = Miz3_inline.prove
 (`!P. (?n. P(&n)) <=> (?x:int. P(abs x))`,
  ("@binding:int.ml:639:4:INT_EXISTS_ABS:0", {miz|!(P:int->bool). ((exists n. P (&n)) <=> (exists x. P (abs x)))
proof
  let P be int->bool;
qed by (GEN_REWRITE_TAC I [TAUT `(p <=> q) <=> (~p <=> ~q)`] THEN REWRITE_TAC [NOT_EXISTS_THM; INT_FORALL_ABS]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A few "pseudo definitions".                                               *)
(* ------------------------------------------------------------------------- *)

let INT_POW = Miz3_inline.prove
 (`(x pow 0 = &1) /\
   (!n. x pow (SUC n) = x * x pow n)`,
  ("@binding:int.ml:648:4:INT_POW:0", {miz|parameter x be int;
x pow 0 = &1 /\ (forall n. x pow SUC n = x * x pow n) by REWRITE_TAC (map INT_OF_REAL_THM (CONJUNCTS real_pow));
|miz}));;

let INT_ABS = Miz3_inline.prove
 (`!x. abs(x) = if &0 <= x then x else --x`,
  ("@binding:int.ml:653:4:INT_ABS:0", {miz|!(x:int). (abs x = (if &0 <= x then x else --x))
proof
  let x be int;
  abs x = (if &0 <= x then x else --x)
  ==> abs x = (if &0 <= x then x else --x) [sufficient]
  proof
    cases;
    suppose &0 <= x [case_hyp];
    qed by REWRITE_TAC, case_hyp;
    suppose ~(&0 <= x) [case_hyp2];
    qed by REWRITE_TAC, case_hyp2;
  end;
qed by MP_TAC (INT_OF_REAL_THM (SPEC `x:real` real_abs)), sufficient;
|miz}));;

let INT_GE = Miz3_inline.prove
 (`!x y. x >= y <=> y <= x`,
  ("@binding:int.ml:658:4:INT_GE:0", {miz|!(x:int) y. (x >= y <=> y <= x) by REWRITE_TAC [int_ge; int_le; real_ge];
|miz}));;

let INT_GT = Miz3_inline.prove
 (`!x y. x > y <=> y < x`,
  ("@binding:int.ml:662:4:INT_GT:0", {miz|!(x:int) y. (x > y <=> y < x) by REWRITE_TAC [int_gt; int_lt; real_gt];
|miz}));;

let INT_LT = Miz3_inline.prove
 (`!x y. x < y <=> ~(y <= x)`,
  ("@binding:int.ml:666:4:INT_LT:0", {miz|!(x:int) y. (x < y <=> ~(y <= x)) by REWRITE_TAC [int_lt; int_le; real_lt];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* An initial bootstrapping procedure for the integers, enhanced later.      *)
(* ------------------------------------------------------------------------- *)

let INT_ARITH =
  let atom_CONV =
    let pth = Miz3_inline.prove
      (`(~(x:int <= y) <=> y + &1 <= x) /\
        (~(x < y) <=> y <= x) /\
        (~(x = y) <=> x + &1 <= y \/ y + &1 <= x) /\
        (x < y <=> x + &1 <= y)`,
       ("@binding:int.ml:676:14:__miz3_local_31414:0", {miz|parameter x y be int;
(~(x <= y) <=> y + &1 <= x) /\
(~(x < y) <=> y <= x) /\
(~(x = y) <=> x + &1 <= y \/ y + &1 <= x) /\
(x < y <=> x + &1 <= y) by REWRITE_TAC [INT_NOT_LE; INT_NOT_LT; INT_NOT_EQ; INT_LT_DISCRETE];
|miz})) in
    GEN_REWRITE_CONV I [pth]
  and bub_CONV = GEN_REWRITE_CONV TOP_SWEEP_CONV
   [int_eq; int_le; int_lt; int_ge; int_gt;
    int_of_num_th; int_neg_th; int_add_th; int_mul_th;
    int_sub_th; int_pow_th; int_abs_th; int_max_th; int_min_th] in
  let base_CONV = TRY_CONV atom_CONV THENC bub_CONV in
  let NNF_NORM_CONV = GEN_NNF_CONV false
   (base_CONV,fun t -> base_CONV t,base_CONV(mk_neg t)) in
  let init_CONV =
    TOP_DEPTH_CONV BETA_CONV THENC
    PRESIMP_CONV THENC
    GEN_REWRITE_CONV DEPTH_CONV [INT_GT; INT_GE] THENC
    NNF_CONV THENC DEPTH_BINOP_CONV `(\/)` CONDS_ELIM_CONV THENC
    NNF_NORM_CONV in
  let p_tm = `p:bool`
  and not_tm = `(~)` in
  let pth = TAUT(mk_eq(mk_neg(mk_neg p_tm),p_tm)) in
  fun tm ->
    let th0 = INST [tm,p_tm] pth
    and th1 = init_CONV (mk_neg tm) in
    let th2 = REAL_ARITH(mk_neg(rand(concl th1))) in
    EQ_MP th0 (EQ_MP (AP_TERM not_tm (SYM th1)) th2);;

let INT_ARITH_TAC = CONV_TAC(EQT_INTRO o INT_ARITH);;

let ASM_INT_ARITH_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (not o is_forall o concl))) THEN
  INT_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* Some pseudo-definitions.                                                  *)
(* ------------------------------------------------------------------------- *)

let INT_SUB = (Miz3_inline.theorem "@binding:int.ml:715:4:INT_SUB:0" {miz|!(x:int) (y:int).
    (int_sub:int->int->int) (x:int) (y:int) =
    (int_add:int->int->int) (x:int) ((int_neg:int->int) (y:int)) [1] by ACCEPT_TAC (INT_ARITH
  (parse_term
     "!(x:int) (y:int).\n    (int_sub:int->int->int) (x:int) (y:int) =\n    (int_add:int->int->int) (x:int) ((int_neg:int->int) (y:int))"));
|miz});;

let INT_MAX = (Miz3_inline.theorem "@binding:int.ml:717:4:INT_MAX:0" {miz|!(x:int) (y:int).
    (int_max:int->int->int) (x:int) (y:int) =
    (if (int_le:int->int->bool) (x:int) (y:int)
     then (y:int)
     else (x:int)) [1] by ACCEPT_TAC (INT_ARITH
  (parse_term
     "!(x:int) (y:int).\n    (int_max:int->int->int) (x:int) (y:int) =\n    (if (int_le:int->int->bool) (x:int) (y:int) then (y:int) else (x:int))"));
|miz});;

let INT_MIN = (Miz3_inline.theorem "@binding:int.ml:719:4:INT_MIN:0" {miz|!(x:int) (y:int).
    (int_min:int->int->int) (x:int) (y:int) =
    (if (int_le:int->int->bool) (x:int) (y:int)
     then (x:int)
     else (y:int)) [1] by ACCEPT_TAC (INT_ARITH
  (parse_term
     "!(x:int) (y:int).\n    (int_min:int->int->int) (x:int) (y:int) =\n    (if (int_le:int->int->bool) (x:int) (y:int) then (x:int) else (y:int))"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Additional useful lemmas.                                                 *)
(* ------------------------------------------------------------------------- *)

let INT_OF_NUM_EXISTS = Miz3_inline.prove
 (`!x:int. (?n. x = &n) <=> &0 <= x`,
  ("@binding:int.ml:725:4:INT_OF_NUM_EXISTS:0", {miz|!(x:int). ((exists n. x = &n) <=> &0 <= x)
proof
  let x be int;
  (exists n. x = &n) ==> &0 <= x [forward]
  proof
    assume exists n. x = &n [given];
    consider n such that x = &n [given_fact] by MESON_TAC, given;
  qed by ASM_SIMP_TAC [INT_POS], given_fact;
  now [backward]
    assume &0 <= x [hyp];
    thus exists n. x = &n
    proof
      forall n. x = &n \/ x = -- &n ==> x = &n [sufficient3] by ASM_INT_ARITH_TAC, hyp;
      (exists n. x = &n \/ x = -- &n) ==> (exists n. x = &n) [sufficient2] by MATCH_MP_TAC MONO_EXISTS, sufficient3;
      (exists n. x = &n) \/ (exists n. x = -- &n) ==> (exists n. x = &n) [sufficient] by REWRITE_TAC [OR_EXISTS_THM], sufficient2;
    qed by MP_TAC (ISPEC `x:int` INT_IMAGE), hyp, sufficient;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let INT_LE_DISCRETE = (Miz3_inline.theorem "@binding:int.ml:732:4:INT_LE_DISCRETE:0" {miz|!(x:int) (y:int).
    (int_le:int->int->bool) (x:int) (y:int) =
    (int_lt:int->int->bool) (x:int)
    ((int_add:int->int->int) (y:int) ((int_of_num:num->int)1)) [1] by ACCEPT_TAC (INT_ARITH (parse_term "!x y:int. x <= y <=> x < y + &1"));
|miz});;

let INT_LE_TRANS_LE = Miz3_inline.prove
 (`!x y:int. x <= y <=> (!z. y <= z ==> x <= z)`,
  ("@binding:int.ml:734:4:INT_LE_TRANS_LE:0", {miz|!(x:int) y. (x <= y <=> (forall z. y <= z ==> x <= z)) by MESON_TAC [INT_LE_TRANS; INT_LE_REFL];
|miz}));;

let INT_LE_TRANS_LT = Miz3_inline.prove
 (`!x y:int. x <= y <=> (!z. y < z ==> x < z)`,
  ("@binding:int.ml:738:4:INT_LE_TRANS_LT:0", {miz|!(x:int) y. (x <= y <=> (forall z. y < z ==> x < z))
proof
  let x y be int;
  x <= y ==> (forall z. y < z ==> x < z) [forward] by INT_ARITH_TAC;
  (forall z. y < z ==> x < z) ==> x <= y [backward] by (DISCH_THEN ((o) MP_TAC (SPEC `y + &1:int`)) THEN INT_ARITH_TAC);
qed by EQ_TAC, forward, backward;
|miz}));;

let INT_MUL_EQ_1 = Miz3_inline.prove
 (`!x y:int. x * y = &1 <=> x = &1 /\ y = &1 \/ x = --(&1) /\ y = --(&1)`,
  ("@binding:int.ml:743:4:INT_MUL_EQ_1:0", {miz|!(x:int) y. (x * y = &1 <=> x = &1 /\ y = &1 \/ x = -- &1 /\ y = -- &1)
proof
  let x y be int;
  (exists n. x = &n) \/ (exists n. x = -- &n)
  ==> (x * y = &1 <=> x = &1 /\ y = &1 \/ x = -- &1 /\ y = -- &1) [sufficient]
  proof
    (exists n. y = &n) \/ (exists n. y = -- &n)
    ==> (exists n. x = &n) \/ (exists n. x = -- &n)
    ==> (x * y = &1 <=> x = &1 /\ y = &1 \/ x = -- &1 /\ y = -- &1) [sufficient2]
    proof
      now [branch]
        let n' n be num;
        assume y = &n [hyp];
        assume x = &n' [hyp2];
        thus x * y = &1 <=> x = &1 /\ y = &1 \/ x = -- &1 /\ y = -- &1
        proof
          n' * n = 1 <=> n' = 1 /\ n = 1 [sufficient3] by REWRITE_TAC [MULT_EQ_1];
        qed by ASM_REWRITE_TAC
          [INT_MUL_LNEG;
          INT_MUL_RNEG;
          INT_NEG_NEG;
          INT_ARITH `~(--(&n:int) = &1)`;
          INT_OF_NUM_MUL;
          INT_ARITH `~(&n:int = -- &1)`;
          INT_OF_NUM_EQ;
          INT_NEG_EQ], hyp, hyp2, sufficient3;
      end;
      now [branch2]
        let n' n be num;
        assume y = &n [hyp3];
        assume x = -- &n' [hyp4];
        thus x * y = &1 <=> x = &1 /\ y = &1 \/ x = -- &1 /\ y = -- &1 by ASM_REWRITE_TAC
          [INT_MUL_LNEG;
          INT_MUL_RNEG;
          INT_NEG_NEG;
          INT_ARITH `~(--(&n:int) = &1)`;
          INT_OF_NUM_MUL;
          INT_ARITH `~(&n:int = -- &1)`;
          INT_OF_NUM_EQ;
          INT_NEG_EQ], hyp3, hyp4;
      end;
      now [branch3]
        let n' n be num;
        assume y = -- &n [hyp5];
        assume x = &n' [hyp6];
        thus x * y = &1 <=> x = &1 /\ y = &1 \/ x = -- &1 /\ y = -- &1 by ASM_REWRITE_TAC
          [INT_MUL_LNEG;
          INT_MUL_RNEG;
          INT_NEG_NEG;
          INT_ARITH `~(--(&n:int) = &1)`;
          INT_OF_NUM_MUL;
          INT_ARITH `~(&n:int = -- &1)`;
          INT_OF_NUM_EQ;
          INT_NEG_EQ], hyp5, hyp6;
      end;
      now [branch4]
        let n' n be num;
        assume y = -- &n [hyp7];
        assume x = -- &n' [hyp8];
        thus x * y = &1 <=> x = &1 /\ y = &1 \/ x = -- &1 /\ y = -- &1
        proof
          n' * n = 1 <=> n' = 1 /\ n = 1 [sufficient4] by REWRITE_TAC [MULT_EQ_1];
        qed by ASM_REWRITE_TAC
          [INT_MUL_LNEG;
          INT_MUL_RNEG;
          INT_NEG_NEG;
          INT_ARITH `~(--(&n:int) = &1)`;
          INT_OF_NUM_MUL;
          INT_ARITH `~(&n:int = -- &1)`;
          INT_OF_NUM_EQ;
          INT_NEG_EQ], hyp7, hyp8, sufficient4;
      end;
    qed by REPEAT STRIP_TAC, branch, branch2, branch3, branch4;
  qed by MP_TAC (ISPEC `y:int` INT_IMAGE), sufficient2;
qed by MP_TAC (ISPEC `x:int` INT_IMAGE), sufficient;
|miz}));;

let INT_ABS_MUL_1 = Miz3_inline.prove
 (`!x y. abs(x * y) = &1 <=> abs(x) = &1 /\ abs(y) = &1`,
  ("@binding:int.ml:754:4:INT_ABS_MUL_1:0", {miz|!(x:int) y. (abs (x * y) = &1 <=> abs x = &1 /\ abs y = &1)
proof
  let x y be int;
  forall a.
      (&0 :int) <= a
      ==> (forall b.
               (&0 :int) <= b ==> (a * b = &1 <=> a = &1 /\ b = &1)) [sufficient5] by REWRITE_TAC [GSYM INT_FORALL_POS; INT_OF_NUM_MUL; INT_OF_NUM_EQ; MULT_EQ_1];
  &0 <= abs x
  ==> (forall b. &0 <= b ==> (abs x * b = &1 <=> abs x = &1 /\ b = &1)) [sufficient4] by SPEC_TAC (`(int_abs:int->int) (x:int)`, `a:int`), sufficient5;
  forall b. &0 <= b ==> (abs x * b = &1 <=> abs x = &1 /\ b = &1) [sufficient3] by MP_TAC (SPEC `x:int` INT_ABS_POS), sufficient4;
  &0 <= abs y ==> (abs x * abs y = &1 <=> abs x = &1 /\ abs y = &1) [sufficient2] by SPEC_TAC (`(int_abs:int->int) (y:int)`, `b:int`), sufficient3;
  abs x * abs y = &1 <=> abs x = &1 /\ abs y = &1 [sufficient] by MP_TAC (SPEC `y:int` INT_ABS_POS), sufficient2;
qed by REWRITE_TAC [INT_ABS_MUL], sufficient;
|miz}));;

let INT_WOP = Miz3_inline.prove
 (`(?x. &0 <= x /\ P x) <=>
   (?x. &0 <= x /\ P x /\ !y. &0 <= y /\ P y ==> x <= y)`,
  ("@binding:int.ml:761:4:INT_WOP:0", {miz|parameter P be int->bool;
(exists x. &0 <= x /\ P x) <=>
(exists x. &0 <= x /\ P x /\ (forall y. &0 <= y /\ P y ==> x <= y))
proof
  (exists n. P (&n)) <=>
  (exists n. P (&n) /\ (forall n'. P (&n') ==> n <= n')) [sufficient3] by (GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN REWRITE_TAC [GSYM NOT_LE; CONTRAPOS_THM]);
  ~(forall n. ~P (&n)) <=>
  ~(forall n. ~(P (&n) /\ (forall n'. P (&n') ==> n <= n'))) [sufficient2] by REWRITE_TAC [NOT_FORALL_THM], sufficient3;
  ~(forall x. &0 <= x ==> ~P x) <=>
  ~(forall x.
        &0 <= x ==> ~(P x /\ (forall y. &0 <= y /\ P y ==> x <= y))) [sufficient] by REWRITE_TAC [IMP_CONJ; GSYM INT_FORALL_POS; INT_OF_NUM_LE], sufficient2;
qed by ONCE_REWRITE_TAC
  [MESON [] `(?x. P x /\ Q x) <=> ~(!x. P x ==> ~Q x)`], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Archimedian property for the integers.                                    *)
(* ------------------------------------------------------------------------- *)

let INT_ARCH = Miz3_inline.prove
 (`!x d. ~(d = &0) ==> ?c. x < c * d`,
  ("@binding:int.ml:773:4:INT_ARCH:0", {miz|!(x:int) d. (~(d = &0) ==> (exists c. x < c * d))
proof
  forall x. (&0 :int) <= x ==> (exists n. x <= &n) [fact] by (REWRITE_TAC [GSYM INT_FORALL_POS; INT_OF_NUM_LE] THEN MESON_TAC [LE_REFL]);
  (((!) :(int->bool)->bool)
   (\(x :int).
    (((?) :(num->bool)->bool)
     (\(n :num).
      (((int_le :int->int->bool) (x :int))
       ((int_of_num :num->int) (n :num))))))) [fact2] by ASM_MESON_TAC [INT_LE_TOTAL], fact;
  forall x d. (&0 :int) < d ==> (exists c. x < c * d) [fact3]
  proof
    let x d be int;
    &1 <= d ==> (exists c. x + &1 <= c * d) [sufficient] by ASM_MESON_TAC
      [INT_POS;
      INT_LE_LMUL;
      INT_ARITH
        `(int_le:int->int->bool)
    ((int_add:int->int->int) (x:int) ((int_of_num:num->int)1))
    ((int_of_num:num->int)(n:num)) /\
    (int_le:int->int->bool)
    ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
    ((int_of_num:num->int)1))
    ((int_mul:int->int->int) ((int_of_num:num->int)(n:num)) (d:int))
    ==> (int_le:int->int->bool)
        ((int_add:int->int->int) (x:int) ((int_of_num:num->int)1))
        ((int_mul:int->int->int) ((int_of_num:num->int)(n:num)) (d:int))`], fact, fact2;
  qed by REWRITE_TAC [INT_LT_DISCRETE; INT_ADD_LID], sufficient;
  forall x d. ~(d = (&0 :int)) ==> (exists c. x < c * d) [fact4] by ASM_MESON_TAC
    [INT_ARITH
       `(int_mul:int->int->int) ((int_neg:int->int) (x:int)) (y:int) =
  (int_mul:int->int->int) (x:int) ((int_neg:int->int) (y:int))`;
    INT_ARITH
      `~((d:int) = (int_of_num:num->int)0)
  ==> (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int) \/
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_neg:int->int) (d:int))`], fact, fact2, fact3;
qed by ASM_MESON_TAC
  [INT_ARITH
     `(int_mul:int->int->int) ((int_neg:int->int) (x:int)) (y:int) =
(int_mul:int->int->int) (x:int) ((int_neg:int->int) (y:int))`;
  INT_ARITH
    `~((d:int) = (int_of_num:num->int)0)
==> (int_lt:int->int->bool) ((int_of_num:num->int)0) (d:int) \/
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_neg:int->int) (d:int))`], fact, fact2, fact3, fact4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definitions of ("Euclidean") integer division and remainder.              *)
(* ------------------------------------------------------------------------- *)

let INT_DIVMOD_EXIST_0 = Miz3_inline.prove
 (`!m n:int. ?q r. if n = &0 then q = &0 /\ r = m
                   else &0 <= r /\ r < abs(n) /\ m = q * n + r`,
  ("@binding:int.ml:796:4:INT_DIVMOD_EXIST_0:0", {miz|!(m:int) n. (exists q r.
    if n = &0
    then q = &0 /\ r = m
    else &0 <= r /\ r < abs n /\ m = q * n + r)
proof
  let m n be int;
  cases;
  suppose n = &0 [case_hyp];
  qed by ASM_REWRITE_TAC [RIGHT_EXISTS_AND_THM; EXISTS_REFL], case_hyp;
  suppose ~(n = &0) [case_hyp2];
    exists q r. &0 <= r /\ r < abs n /\ m = q * n + r [sufficient]
    proof
      exists r q. &0 <= r /\ r < abs n /\ m = q * n + r [sufficient2]
      proof
        exists r. &0 <= r /\ (exists q. m = n * q + r) [first]
        proof
          (exists c. --m < c * n)
          ==> (exists r. &0 <= r /\ (exists q. m = n * q + r)) [sufficient3]
          proof
            assume exists c. --m < c * n [given];
            consider s such that --m < s * n [given_fact] by MESON_TAC, given;
            take m + s * n;
            thus &0 <= m + s * n by ASM_INT_ARITH_TAC, case_hyp2, given_fact;
            thus exists q. m = n * q + m + s * n
            proof
              take --s;
            qed by INT_ARITH_TAC, case_hyp2, given_fact;
          end;
        qed by FIRST_ASSUM
          ((o) ((o) MP_TAC (SPEC `--m:int`)) (MATCH_MP INT_ARCH)), case_hyp2, sufficient3;
        (exists r. &0 <= r /\ (exists q. m = n * q + r))
        ==> (exists r q. &0 <= r /\ r < abs n /\ m = q * n + r) [second]
        proof
          (exists r.
               &0 <= r /\
               (exists q. m = n * q + r) /\
               (forall y. &0 <= y /\ (exists q. m = n * q + y) ==> r <= y))
          ==> (exists r q. &0 <= r /\ r < abs n /\ m = q * n + r) [sufficient4]
          proof
            forall r.
                &0 <= r /\
                (exists q. m = n * q + r) /\
                (forall y. &0 <= y /\ (exists q. m = n * q + y) ==> r <= y)
                ==> (exists q. &0 <= r /\ r < abs n /\ m = q * n + r) [sufficient5]
            proof
              let r be int;
              (exists q.
                   &0 <= r /\
                   m = n * q + r /\
                   (forall y. (exists q. &0 <= y /\ m = n * q + y) ==> r <= y))
              ==> (exists q. &0 <= r /\ r < abs n /\ m = q * n + r) [sufficient6]
              proof
                forall q.
                    &0 <= r /\
                    m = n * q + r /\
                    (forall y. (exists q. &0 <= y /\ m = n * q + y) ==> r <= y)
                    ==> &0 <= r /\ r < abs n /\ m = q * n + r [sufficient7]
                proof
                  let q be int;
                  assume &0 <= r /\
                  m = n * q + r /\
                  (forall y. (exists q. &0 <= y /\ m = n * q + y) ==> r <= y) [hyp];
                  &0 <= r [part] by MESON_TAC, hyp;
                  m = n * q + r [part2] by MESON_TAC, hyp;
                  forall y. (exists q. &0 <= y /\ m = n * q + y) ==> r <= y [part3] by MESON_TAC, hyp;
                  (exists q. &0 <= r - abs n /\ m = n * q + r - abs n) ==> r <= r - abs n [fact] by SPEC
                    `(int_sub:int->int->int) (r:int) ((int_abs:int->int) (n:int))`, part3;
                  (&0 <= r - abs n /\
                   m = n * (if &0 <= n then q + &1 else q - &1) + r - abs n
                   ==> r <= r - abs n)
                  ==> r < abs n /\ n * q + r = q * n + r [sufficient11] by ASM_INT_ARITH_TAC, case_hyp2, part, part2;
                  (forall q. &0 <= r - abs n /\ m = n * q + r - abs n ==> r <= r - abs n)
                  ==> r < abs n /\ n * q + r = q * n + r [sufficient10] by DISCH_THEN
                    ((o) MP_TAC
                       (SPEC
                          `if (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
                   then (int_add:int->int->int) (q:int) ((int_of_num:num->int)1)
                   else (int_sub:int->int->int) (q:int) ((int_of_num:num->int)1)`)), case_hyp2, part, part2, sufficient11;
                  ((exists q. &0 <= r - abs n /\ m = n * q + r - abs n)
                   ==> r <= r - abs n)
                  ==> r < abs n /\ n * q + r = q * n + r [sufficient9] by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient10;
                  r < abs n /\ n * q + r = q * n + r [sufficient8] by MATCH_MP_TAC, sufficient9, fact;
                qed by ASM_REWRITE_TAC [], case_hyp2, part, part2, part3, sufficient8;
              qed by MATCH_MP_TAC MONO_EXISTS, sufficient7;
            qed by REWRITE_TAC [LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM], sufficient6;
          qed by MATCH_MP_TAC MONO_EXISTS, sufficient5;
        qed by GEN_REWRITE_TAC LAND_CONV [INT_WOP], case_hyp2, sufficient4;
      qed by SUBGOAL_THEN `?r. &0 <= r /\ ?q:int. m = n * q + r` MP_TAC, case_hyp2, first, second;
    qed by GEN_REWRITE_TAC I [SWAP_EXISTS_THM], case_hyp2, sufficient2;
  qed by ASM_REWRITE_TAC [RIGHT_EXISTS_AND_THM; EXISTS_REFL], case_hyp2, sufficient;
end;
|miz}));;

parse_as_infix("div",(22,"left"));;
parse_as_infix("rem",(22,"left"));;

let INT_DIVISION_0 =  new_specification ["div"; "rem"]
  (REWRITE_RULE[SKOLEM_THM] INT_DIVMOD_EXIST_0);;

let INT_DIVISION = Miz3_inline.prove
 (`!m n. ~(n = &0)
         ==> m = m div n * n + m rem n /\ &0 <= m rem n /\ m rem n < abs n`,
  ("@binding:int.ml:822:4:INT_DIVISION:0", {miz|!m n. (~(n = &0)
==> m = m div n * n + m rem n /\ &0 <= m rem n /\ m rem n < abs n) by MESON_TAC [INT_DIVISION_0];
|miz}));;

let INT_DIVISION_SIMP = Miz3_inline.prove
 (`!m n. m div n * n + m rem n = m`,
  ("@binding:int.ml:827:4:INT_DIVISION_SIMP:0", {miz|!(m:int) (n:int).
    (int_add:int->int->int)
    ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
    ((m:int) rem (n:int)) =
    (m:int) [1]
proof
  !(n:int) (m:int).
      (if (n:int) = (int_of_num:num->int)0
       then (m:int) div (n:int) = (int_of_num:num->int)0 /\
            (m:int) rem (n:int) = (m:int)
       else (int_le:int->int->bool) ((int_of_num:num->int)0)
            ((m:int) rem (n:int)) /\
            (int_lt:int->int->bool) ((m:int) rem (n:int))
            ((int_abs:int->int) (n:int)) /\
            (m:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
            ((m:int) rem (n:int)))
      ==> (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
          ((m:int) rem (n:int)) =
          (m:int) [2]
  proof
    let n m be int;
    (n:int) = (int_of_num:num->int)0
    ==> (m:int) div (n:int) = (int_of_num:num->int)0 /\
        (m:int) rem (n:int) = (m:int)
    ==> (int_add:int->int->int)
        ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
        ((m:int) rem (n:int)) =
        (m:int) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
      (m:int) div (int_of_num:num->int)0 = (int_of_num:num->int)0 /\
      (m:int) rem (int_of_num:num->int)0 = (m:int)
      ==> (int_add:int->int->int)
          ((int_mul:int->int->int) ((int_of_num:num->int)0)
          ((int_of_num:num->int)0))
          (m:int) =
          (m:int) [5] by MIZ3_HOL_CONTEXT [""] (CONV_TAC INT_ARITH),4;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC []),4,5;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((m:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((m:int) rem (n:int))
        ((int_abs:int->int) (n:int)) /\
        (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
        ((m:int) rem (n:int))
    ==> (int_add:int->int->int)
        ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
        ((m:int) rem (n:int)) =
        (m:int) [6]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [7];
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((m:int) rem (n:int)) /\
      (int_lt:int->int->bool) ((m:int) rem (n:int))
      ((int_abs:int->int) (n:int)) /\
      (m:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
      ((m:int) rem (n:int))
      ==> (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
          ((m:int) rem (n:int)) =
          (m:int) [8] by MIZ3_HOL_CONTEXT [""] (CONV_TAC INT_ARITH),7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC []),7,8;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,6;
  (!(m:int) (n:int).
       if (n:int) = (int_of_num:num->int)0
       then (m:int) div (n:int) = (int_of_num:num->int)0 /\
            (m:int) rem (n:int) = (m:int)
       else (int_le:int->int->bool) ((int_of_num:num->int)0)
            ((m:int) rem (n:int)) /\
            (int_lt:int->int->bool) ((m:int) rem (n:int))
            ((int_abs:int->int) (n:int)) /\
            (m:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
            ((m:int) rem (n:int)))
  ==> (!(m:int) (n:int).
           (int_add:int->int->int)
           ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
           ((m:int) rem (n:int)) =
           (m:int)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC INT_DIVISION_0),9;
|miz}));;

let INT_REM_POS = Miz3_inline.prove
 (`!a b. ~(b = &0) ==> &0 <= a rem b`,
  ("@binding:int.ml:832:4:INT_REM_POS:0", {miz|forall a b. ~(b = &0) ==> &0 <= a rem b by MESON_TAC [INT_DIVISION];
|miz}));;

let INT_DIV_0 = Miz3_inline.prove
 (`!m. m div &0 = &0`,
  ("@binding:int.ml:836:4:INT_DIV_0:0", {miz|forall m. m div &0 = &0 by MESON_TAC [INT_DIVISION_0];
|miz}));;

let INT_REM_0 = Miz3_inline.prove
 (`!m. m rem &0 = m`,
  ("@binding:int.ml:840:4:INT_REM_0:0", {miz|forall m. m rem &0 = m by MESON_TAC [INT_DIVISION_0];
|miz}));;

let INT_REM_POS_EQ = Miz3_inline.prove
 (`!m n. &0 <= m rem n <=> n = &0 ==> &0 <= m`,
  ("@binding:int.ml:844:4:INT_REM_POS_EQ:0", {miz|forall m n. &0 <= m rem n <=> n = &0 ==> &0 <= m
proof
  let m n be int;
  cases;
  suppose n = &0 [case_hyp];
  qed by ASM_SIMP_TAC [INT_REM_0; INT_REM_POS], case_hyp;
  suppose ~(n = &0) [case_hyp2];
  qed by ASM_SIMP_TAC [INT_REM_0; INT_REM_POS], case_hyp2;
end;
|miz}));;

let INT_REM_DIV = Miz3_inline.prove
 (`!m n. m rem n = m - m div n * n`,
  ("@binding:int.ml:849:4:INT_REM_DIV:0", {miz|forall m n. m rem n = m - m div n * n by REWRITE_TAC [INT_ARITH `a:int = b - c <=> c + a = b`; INT_DIVISION_SIMP];
|miz}));;

let INT_LT_REM = Miz3_inline.prove
 (`!x n. &0 < n ==> x rem n < n`,
  ("@binding:int.ml:854:4:INT_LT_REM:0", {miz|forall x n. &0 < n ==> x rem n < n by MESON_TAC
  [INT_DIVISION;
  INT_LT_REFL;
  INT_ARITH `&0:int < n ==> abs n = n`];
|miz}));;

let INT_LT_REM_EQ = Miz3_inline.prove
 (`!m n. m rem n < n <=> &0 < n \/ n = &0 /\ m < &0`,
  ("@binding:int.ml:858:4:INT_LT_REM_EQ:0", {miz|forall m n. m rem n < n <=> &0 < n \/ n = &0 /\ m < &0
proof
  let m n be int;
  cases;
  suppose n = &0 [case_hyp];
  qed by ASM_SIMP_TAC [INT_REM_0; INT_LT_REFL], case_hyp;
  suppose ~(n = &0) [case_hyp2];
    m rem n < n <=> &0 < n [sufficient]
    proof
      m rem n < n ==> &0 < n [forward]
      proof
        &0 <= m rem n [sufficient2] by ASM_SIMP_TAC [INT_REM_POS], case_hyp2;
      qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] INT_LET_TRANS), sufficient2;
      &0 < n ==> m rem n < n [backward] by REWRITE_TAC [INT_LT_REM];
    qed by EQ_TAC, forward, backward;
  qed by ASM_SIMP_TAC [INT_REM_0; INT_LT_REFL], case_hyp2, sufficient;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Arithmetic operations on integers. Essentially a clone of stuff for reals *)
(* in the file "calc_int.ml", except for div and rem, which are more like N. *)
(* ------------------------------------------------------------------------- *)

let INT_LE_CONV,INT_LT_CONV,INT_GE_CONV,INT_GT_CONV,INT_EQ_CONV =
  let tth =
    TAUT `(F /\ F <=> F) /\ (F /\ T <=> F) /\
          (T /\ F <=> F) /\ (T /\ T <=> T)` in
  let nth = TAUT `(~T <=> F) /\ (~F <=> T)` in
  let NUM2_EQ_CONV = BINOP_CONV NUM_EQ_CONV THENC GEN_REWRITE_CONV I [tth] in
  let NUM2_NE_CONV =
    RAND_CONV NUM2_EQ_CONV THENC
    GEN_REWRITE_CONV I [nth] in
  let [pth_le1; pth_le2a; pth_le2b; pth_le3] = (CONJUNCTS o prove)
   (`(--(&m) <= &n <=> T) /\
     (&m <= &n <=> m <= n) /\
     (--(&m) <= --(&n) <=> n <= m) /\
     (&m <= --(&n) <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC[INT_LE_NEG2] THEN
    REWRITE_TAC[INT_LE_LNEG; INT_LE_RNEG] THEN
    REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_LE; LE_0] THEN
    REWRITE_TAC[LE; ADD_EQ_0]) in
  let INT_LE_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_le1];
    GEN_REWRITE_CONV I [pth_le2a; pth_le2b] THENC NUM_LE_CONV;
    GEN_REWRITE_CONV I [pth_le3] THENC NUM2_EQ_CONV] in
  let [pth_lt1; pth_lt2a; pth_lt2b; pth_lt3] = (CONJUNCTS o prove)
   (`(&m < --(&n) <=> F) /\
     (&m < &n <=> m < n) /\
     (--(&m) < --(&n) <=> n < m) /\
     (--(&m) < &n <=> ~((m = 0) /\ (n = 0)))`,
    REWRITE_TAC[pth_le1; pth_le2a; pth_le2b; pth_le3;
                GSYM NOT_LE; INT_LT] THEN
    CONV_TAC TAUT) in
  let INT_LT_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_lt1];
    GEN_REWRITE_CONV I [pth_lt2a; pth_lt2b] THENC NUM_LT_CONV;
    GEN_REWRITE_CONV I [pth_lt3] THENC NUM2_NE_CONV] in
  let [pth_ge1; pth_ge2a; pth_ge2b; pth_ge3] = (CONJUNCTS o prove)
   (`(&m >= --(&n) <=> T) /\
     (&m >= &n <=> n <= m) /\
     (--(&m) >= --(&n) <=> m <= n) /\
     (--(&m) >= &n <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC[pth_le1; pth_le2a; pth_le2b; pth_le3; INT_GE] THEN
    CONV_TAC TAUT) in
  let INT_GE_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_ge1];
    GEN_REWRITE_CONV I [pth_ge2a; pth_ge2b] THENC NUM_LE_CONV;
    GEN_REWRITE_CONV I [pth_ge3] THENC NUM2_EQ_CONV] in
  let [pth_gt1; pth_gt2a; pth_gt2b; pth_gt3] = (CONJUNCTS o prove)
   (`(--(&m) > &n <=> F) /\
     (&m > &n <=> n < m) /\
     (--(&m) > --(&n) <=> m < n) /\
     (&m > --(&n) <=> ~((m = 0) /\ (n = 0)))`,
    REWRITE_TAC[pth_lt1; pth_lt2a; pth_lt2b; pth_lt3; INT_GT] THEN
    CONV_TAC TAUT) in
  let INT_GT_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_gt1];
    GEN_REWRITE_CONV I [pth_gt2a; pth_gt2b] THENC NUM_LT_CONV;
    GEN_REWRITE_CONV I [pth_gt3] THENC NUM2_NE_CONV] in
  let [pth_eq1a; pth_eq1b; pth_eq2a; pth_eq2b] = (CONJUNCTS o prove)
   (`((&m = &n) <=> (m = n)) /\
     ((--(&m) = --(&n)) <=> (m = n)) /\
     ((--(&m) = &n) <=> (m = 0) /\ (n = 0)) /\
     ((&m = --(&n)) <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC[GSYM INT_LE_ANTISYM; GSYM LE_ANTISYM] THEN
    REWRITE_TAC[pth_le1; pth_le2a; pth_le2b; pth_le3; LE; LE_0] THEN
    CONV_TAC TAUT) in
  let INT_EQ_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_eq1a; pth_eq1b] THENC NUM_EQ_CONV;
    GEN_REWRITE_CONV I [pth_eq2a; pth_eq2b] THENC NUM2_EQ_CONV] in
  INT_LE_CONV,INT_LT_CONV,
  INT_GE_CONV,INT_GT_CONV,INT_EQ_CONV;;

let INT_NEG_CONV =
  let pth = Miz3_inline.prove
   (`(--(&0) = &0) /\
     (--(--(&x)) = &x)`,
    ("@binding:int.ml:942:12:__miz3_local_42603:0", {miz|parameter x be num;
(int_neg:int->int) ((int_of_num:num->int)0) = (int_of_num:num->int)0 /\
(int_neg:int->int) ((int_neg:int->int) ((int_of_num:num->int)(x:num))) =
(int_of_num:num->int)(x:num) [1] by REWRITE_TAC [INT_NEG_NEG; INT_NEG_0];
|miz})) in
  GEN_REWRITE_CONV I [pth];;

let INT_MUL_CONV =
  let pth0 = Miz3_inline.prove
   (`(&0 * &x = &0) /\
     (&0 * --(&x) = &0) /\
     (&x * &0 = &0) /\
     (--(&x) * &0 = &0)`,
    ("@binding:int.ml:949:13:__miz3_local_42762:0", {miz|parameter x be num;
(int_mul:int->int->int) ((int_of_num:num->int)0)
((int_of_num:num->int)(x:num)) =
(int_of_num:num->int)0 /\
(int_mul:int->int->int) ((int_of_num:num->int)0)
((int_neg:int->int) ((int_of_num:num->int)(x:num))) =
(int_of_num:num->int)0 /\
(int_mul:int->int->int) ((int_of_num:num->int)(x:num))
((int_of_num:num->int)0) =
(int_of_num:num->int)0 /\
(int_mul:int->int->int)
((int_neg:int->int) ((int_of_num:num->int)(x:num)))
((int_of_num:num->int)0) =
(int_of_num:num->int)0 [1] by REWRITE_TAC [INT_MUL_LZERO; INT_MUL_RZERO];
|miz}))
  and pth1,pth2 = (CONJ_PAIR o prove)
   (`((&m * &n = &(m * n)) /\
      (--(&m) * --(&n) = &(m * n))) /\
     ((--(&m) * &n = --(&(m * n))) /\
      (&m * --(&n) = --(&(m * n))))`,
    REWRITE_TAC[INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG] THEN
    REWRITE_TAC[INT_OF_NUM_MUL]) in
  FIRST_CONV
   [GEN_REWRITE_CONV I [pth0];
    GEN_REWRITE_CONV I [pth1] THENC RAND_CONV NUM_MULT_CONV;
    GEN_REWRITE_CONV I [pth2] THENC RAND_CONV(RAND_CONV NUM_MULT_CONV)];;

let INT_ADD_CONV =
  let neg_tm = `(--)` in
  let amp_tm = `&` in
  let add_tm = `(+)` in
  let dest = dest_binop `(+)` in
  let m_tm = `m:num` and n_tm = `n:num` in
  let pth0 = Miz3_inline.prove
   (`(--(&m) + &m = &0) /\
     (&m + --(&m) = &0)`,
    ("@binding:int.ml:973:13:__miz3_local_43554:0", {miz|parameter m be num;
(int_add:int->int->int)
((int_neg:int->int) ((int_of_num:num->int)(m:num)))
((int_of_num:num->int)(m:num)) =
(int_of_num:num->int)0 /\
(int_add:int->int->int) ((int_of_num:num->int)(m:num))
((int_neg:int->int) ((int_of_num:num->int)(m:num))) =
(int_of_num:num->int)0 [1] by REWRITE_TAC [INT_ADD_LINV; INT_ADD_RINV];
|miz})) in
  let [pth1; pth2; pth3; pth4; pth5; pth6] = (CONJUNCTS o prove)
   (`(--(&m) + --(&n) = --(&(m + n))) /\
     (--(&m) + &(m + n) = &n) /\
     (--(&(m + n)) + &m = --(&n)) /\
     (&(m + n) + --(&m) = &n) /\
     (&m + --(&(m + n)) = --(&n)) /\
     (&m + &n = &(m + n))`,
    REWRITE_TAC[GSYM INT_OF_NUM_ADD; INT_NEG_ADD] THEN
    REWRITE_TAC[INT_ADD_ASSOC; INT_ADD_LINV; INT_ADD_LID] THEN
    REWRITE_TAC[INT_ADD_RINV; INT_ADD_LID] THEN
    ONCE_REWRITE_TAC[INT_ADD_SYM] THEN
    REWRITE_TAC[INT_ADD_ASSOC; INT_ADD_LINV; INT_ADD_LID] THEN
    REWRITE_TAC[INT_ADD_RINV; INT_ADD_LID]) in
  GEN_REWRITE_CONV I [pth0] ORELSEC
  (fun tm ->
    try let l,r = dest tm in
        if not(is_intconst l) || not(is_intconst r) then failwith ""
        else if rator l = neg_tm then
          if rator r = neg_tm then
            let th1 = INST [rand(rand l),m_tm; rand(rand r),n_tm] pth1 in
            let tm1 = rand(rand(rand(concl th1))) in
            let th2 = AP_TERM neg_tm (AP_TERM amp_tm (NUM_ADD_CONV tm1)) in
            TRANS th1 th2
          else
            let m = rand(rand l) and n = rand r in
            let m' = dest_numeral m and n' = dest_numeral n in
            if m' <=/ n' then
              let p = mk_numeral (n' -/ m') in
              let th1 = INST [m,m_tm; p,n_tm] pth2 in
              let th2 = NUM_ADD_CONV (rand(rand(lhand(concl th1)))) in
              let th3 = AP_TERM (rator tm) (AP_TERM amp_tm (SYM th2)) in
              TRANS th3 th1
            else
              let p = mk_numeral (m' -/ n') in
              let th1 = INST [n,m_tm; p,n_tm] pth3 in
              let th2 = NUM_ADD_CONV (rand(rand(lhand(lhand(concl th1))))) in
              let th3 = AP_TERM neg_tm (AP_TERM amp_tm (SYM th2)) in
              let th4 = AP_THM (AP_TERM add_tm th3) (rand tm) in
              TRANS th4 th1
        else
          if rator r = neg_tm then
            let m = rand l and n = rand(rand r) in
            let m' = dest_numeral m and n' = dest_numeral n in
            if n' <=/ m' then
              let p = mk_numeral (m' -/ n') in
              let th1 = INST [n,m_tm; p,n_tm] pth4 in
              let th2 = NUM_ADD_CONV (rand(lhand(lhand(concl th1)))) in
              let th3 = AP_TERM add_tm (AP_TERM amp_tm (SYM th2)) in
              let th4 = AP_THM th3 (rand tm) in
              TRANS th4 th1
            else
             let p = mk_numeral (n' -/ m') in
             let th1 = INST [m,m_tm; p,n_tm] pth5 in
             let th2 = NUM_ADD_CONV (rand(rand(rand(lhand(concl th1))))) in
             let th3 = AP_TERM neg_tm (AP_TERM amp_tm (SYM th2)) in
             let th4 = AP_TERM (rator tm) th3 in
             TRANS th4 th1
          else
            let th1 = INST [rand l,m_tm; rand r,n_tm] pth6 in
            let tm1 = rand(rand(concl th1)) in
            let th2 = AP_TERM amp_tm (NUM_ADD_CONV tm1) in
            TRANS th1 th2
    with Failure _ -> failwith "INT_ADD_CONV");;

let INT_SUB_CONV =
  GEN_REWRITE_CONV I [INT_SUB] THENC
  TRY_CONV(RAND_CONV INT_NEG_CONV) THENC
  INT_ADD_CONV;;

let INT_POW_CONV =
  let pth1,pth2 = (CONJ_PAIR o prove)
   (`(&x pow n = &(x EXP n)) /\
     ((--(&x)) pow n = if EVEN n then &(x EXP n) else --(&(x EXP n)))`,
    REWRITE_TAC[INT_OF_NUM_POW; INT_POW_NEG]) in
  let tth = Miz3_inline.prove
   (`((if T then x:int else y) = x) /\ ((if F then x:int else y) = y)`,
    ("@binding:int.ml:1051:12:__miz3_local_46931:0", {miz|parameter x y be int;
(if (T:bool) then (x:int) else (y:int)) = (x:int) /\
(if (F:bool) then (x:int) else (y:int)) = (y:int) [1] by REWRITE_TAC [];
|miz})) in
  let neg_tm = `(--)` in
  (GEN_REWRITE_CONV I [pth1] THENC RAND_CONV NUM_EXP_CONV) ORELSEC
  (GEN_REWRITE_CONV I [pth2] THENC
   RATOR_CONV(RATOR_CONV(RAND_CONV NUM_EVEN_CONV)) THENC
   GEN_REWRITE_CONV I [tth] THENC
   (fun tm -> if rator tm = neg_tm then RAND_CONV(RAND_CONV NUM_EXP_CONV) tm
              else RAND_CONV NUM_EXP_CONV  tm));;

let INT_ABS_CONV =
  let pth = Miz3_inline.prove
   (`(abs(--(&x)) = &x) /\
     (abs(&x) = &x)`,
    ("@binding:int.ml:1063:12:__miz3_local_47408:0", {miz|parameter x be num;
(int_abs:int->int) ((int_neg:int->int) ((int_of_num:num->int)(x:num))) =
(int_of_num:num->int)(x:num) /\
(int_abs:int->int) ((int_of_num:num->int)(x:num)) =
(int_of_num:num->int)(x:num) [1] by REWRITE_TAC [INT_ABS_NEG; INT_ABS_NUM];
|miz})) in
  GEN_REWRITE_CONV I [pth];;

let INT_MAX_CONV =
  REWR_CONV INT_MAX THENC
  RATOR_CONV(RATOR_CONV(RAND_CONV INT_LE_CONV)) THENC
  GEN_REWRITE_CONV I [COND_CLAUSES];;

let INT_MIN_CONV =
  REWR_CONV INT_MIN THENC
  RATOR_CONV(RATOR_CONV(RAND_CONV INT_LE_CONV)) THENC
  GEN_REWRITE_CONV I [COND_CLAUSES];;

let INT_SGN_CONV =
  GEN_REWRITE_CONV I [INT_SGN] THENC
  RATOR_CONV(LAND_CONV INT_LT_CONV) THENC
  (GEN_REWRITE_CONV I [CONJUNCT1(SPEC_ALL COND_CLAUSES)] ORELSEC
   (GEN_REWRITE_CONV I [CONJUNCT2(SPEC_ALL COND_CLAUSES)] THENC
    RATOR_CONV(LAND_CONV INT_LT_CONV) THENC
    GEN_REWRITE_CONV I [COND_CLAUSES]));;

(* ------------------------------------------------------------------------- *)
(* Instantiate the normalizer.                                               *)
(* ------------------------------------------------------------------------- *)

let INT_POLY_CONV =
  let sth = Miz3_inline.prove
   (`(!x y z. x + (y + z) = (x + y) + z) /\
     (!x y. x + y = y + x) /\
     (!x. &0 + x = x) /\
     (!x y z. x * (y * z) = (x * y) * z) /\
     (!x y. x * y = y * x) /\
     (!x. &1 * x = x) /\
     (!x. &0 * x = &0) /\
     (!x y z. x * (y + z) = x * y + x * z) /\
     (!x. x pow 0 = &1) /\
     (!x n. x pow (SUC n) = x * x pow n)`,
    ("@binding:int.ml:1092:12:__miz3_local_48402:0", {miz|(!(x:int) (y:int) (z:int).
     (int_add:int->int->int) (x:int)
     ((int_add:int->int->int) (y:int) (z:int)) =
     (int_add:int->int->int) ((int_add:int->int->int) (x:int) (y:int))
     (z:int)) /\
(!(x:int) (y:int).
     (int_add:int->int->int) (x:int) (y:int) =
     (int_add:int->int->int) (y:int) (x:int)) /\
(!(x:int).
     (int_add:int->int->int) ((int_of_num:num->int)0) (x:int) = (x:int)) /\
(!(x:int) (y:int) (z:int).
     (int_mul:int->int->int) (x:int)
     ((int_mul:int->int->int) (y:int) (z:int)) =
     (int_mul:int->int->int) ((int_mul:int->int->int) (x:int) (y:int))
     (z:int)) /\
(!(x:int) (y:int).
     (int_mul:int->int->int) (x:int) (y:int) =
     (int_mul:int->int->int) (y:int) (x:int)) /\
(!(x:int).
     (int_mul:int->int->int) ((int_of_num:num->int)1) (x:int) = (x:int)) /\
(!(x:int).
     (int_mul:int->int->int) ((int_of_num:num->int)0) (x:int) =
     (int_of_num:num->int)0) /\
(!(x:int) (y:int) (z:int).
     (int_mul:int->int->int) (x:int)
     ((int_add:int->int->int) (y:int) (z:int)) =
     (int_add:int->int->int) ((int_mul:int->int->int) (x:int) (y:int))
     ((int_mul:int->int->int) (x:int) (z:int))) /\
(!(x:int). (int_pow:int->num->int) (x:int) 0 = (int_of_num:num->int)1) /\
(!(x:int) (n:num).
     (int_pow:int->num->int) (x:int) ((SUC:num->num) (n:num)) =
     (int_mul:int->int->int) (x:int)
     ((int_pow:int->num->int) (x:int) (n:num))) [1]
proof
  (!(x:int) (y:int) (z:int).
       (int_add:int->int->int) (x:int)
       ((int_add:int->int->int) (y:int) (z:int)) =
       (int_add:int->int->int)
       ((int_add:int->int->int) (x:int) (y:int))
       (z:int)) /\
  (!(x:int) (y:int).
       (int_add:int->int->int) (x:int) (y:int) =
       (int_add:int->int->int) (y:int) (x:int)) /\
  (!(x:int).
       (int_add:int->int->int) ((int_of_num:num->int)0) (x:int) =
       (x:int)) /\
  (!(x:int) (y:int) (z:int).
       (int_mul:int->int->int) (x:int)
       ((int_mul:int->int->int) (y:int) (z:int)) =
       (int_mul:int->int->int)
       ((int_mul:int->int->int) (x:int) (y:int))
       (z:int)) /\
  (!(x:int) (y:int).
       (int_mul:int->int->int) (x:int) (y:int) =
       (int_mul:int->int->int) (y:int) (x:int)) /\
  (!(x:int).
       (int_mul:int->int->int) ((int_of_num:num->int)1) (x:int) =
       (x:int)) /\
  (!(x:int).
       (int_mul:int->int->int) ((int_of_num:num->int)0) (x:int) =
       (int_of_num:num->int)0) /\
  (!(x:int) (y:int) (z:int).
       (int_mul:int->int->int) (x:int)
       ((int_add:int->int->int) (y:int) (z:int)) =
       (int_add:int->int->int)
       ((int_mul:int->int->int) (x:int) (y:int))
       ((int_mul:int->int->int) (x:int) (z:int))) [2] by INT_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_POW]),2;
|miz}))
  and rth = Miz3_inline.prove
   (`(!x. --x = --(&1) * x) /\
     (!x y. x - y = x + --(&1) * y)`,
    ("@binding:int.ml:1104:12:__miz3_local_48805:0", {miz|(!(x:int).
     (int_neg:int->int) (x:int) =
     (int_mul:int->int->int)
     ((int_neg:int->int) ((int_of_num:num->int)1))
     (x:int)) /\
(!(x:int) (y:int).
     (int_sub:int->int->int) (x:int) (y:int) =
     (int_add:int->int->int) (x:int)
     ((int_mul:int->int->int)
      ((int_neg:int->int) ((int_of_num:num->int)1))
     (y:int))) [1] by INT_ARITH_TAC;
|miz}))
  and is_semiring_constant = is_intconst
  and SEMIRING_ADD_CONV = INT_ADD_CONV
  and SEMIRING_MUL_CONV = INT_MUL_CONV
  and SEMIRING_POW_CONV = INT_POW_CONV in
  let _,_,_,_,_,INT_POLY_CONV =
    SEMIRING_NORMALIZERS_CONV sth rth
     (is_semiring_constant,
      SEMIRING_ADD_CONV,SEMIRING_MUL_CONV,SEMIRING_POW_CONV)
     (<) in
  INT_POLY_CONV;;

(* ------------------------------------------------------------------------- *)
(* Instantiate the ring and ideal procedures.                                *)
(* ------------------------------------------------------------------------- *)

let INT_RING,int_ideal_cofactors =
  let INT_INTEGRAL = Miz3_inline.prove
   (`(!x. &0 * x = &0) /\
     (!x y z. (x + y = x + z) <=> (y = z)) /\
     (!w x y z. (w * y + x * z = w * z + x * y) <=> (w = x) \/ (y = z))`,
    ("@binding:int.ml:1124:21:__miz3_local_49547:0", {miz|(forall (x :int). &0 * (x :int) = &0) /\
(forall (x :int) y z. (x :int) + y = (x :int) + z <=> y = z) /\
(forall w (x :int) y z.
     w * y + (x :int) * z = w * z + (x :int) * y <=>
     w = (x :int) \/ y = z)
proof
  (forall x. (&0 :int) * x - (&0 :int) = (&0 :int)) /\
  (forall x y z. (x + y) - (x + z) = (&0 :int) <=> y - z = (&0 :int)) /\
  (forall w x y z.
       (w * y + x * z) - (w * z + x * y) = (&0 :int) <=>
       w - x = (&0 :int) \/ y - z = (&0 :int)) [sufficient] by (REWRITE_TAC [GSYM INT_ENTIRE] THEN INT_ARITH_TAC);
qed by ONCE_REWRITE_TAC [GSYM INT_SUB_0], sufficient;
|miz}))
  and int_ty = `:int` in
  let pure,ideal =
  RING_AND_IDEAL_CONV
      (dest_intconst,mk_intconst,INT_EQ_CONV,
       `(--):int->int`,`(+):int->int->int`,`(-):int->int->int`,
       genvar bool_ty,`(*):int->int->int`,genvar bool_ty,
       `(pow):int->num->int`,
       INT_INTEGRAL,TRUTH,INT_POLY_CONV) in
  pure,
  (fun tms tm -> if forall (fun t -> type_of t = int_ty) (tm::tms)
                 then ideal tms tm
                 else failwith
                  "int_ideal_cofactors: not all terms have type :int");;

(* ------------------------------------------------------------------------- *)
(* Set up overloading so we can use same symbols for N, Z and even R.        *)
(* ------------------------------------------------------------------------- *)

make_overloadable "divides" `:A->A->bool`;;
make_overloadable "mod" `:A->A->A->bool`;;
make_overloadable "coprime" `:A#A->bool`;;
make_overloadable "gcd" `:A#A->A`;;
make_overloadable "lcm" `:A#A->A`;;

(* ------------------------------------------------------------------------- *)
(* The general notion of congruence: just syntax for equivalence relation.   *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("==",(10,"right"));;

let cong = new_definition
  `(x == y) (rel:A->A->bool) <=> rel x y`;;

(* ------------------------------------------------------------------------- *)
(* Get real moduli defined and out of the way first.                         *)
(* ------------------------------------------------------------------------- *)

let real_mod = new_definition
  `real_mod n (x:real) y = ?q. integer q /\ x - y = q * n`;;

overload_interface ("mod",`real_mod`);;

(* ------------------------------------------------------------------------- *)
(* Integer divisibility.                                                     *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("divides",(12,"right"));;
overload_interface("divides",`int_divides:int->int->bool`);;

let int_divides = new_definition
  `a divides b <=> ?x:int. b = a * x`;;

let INT_DIVIDES_LE = Miz3_inline.prove
 (`!x y:int. x divides y ==> abs(x) <= abs(y) \/ y = &0`,
  ("@binding:int.ml:1185:4:INT_DIVIDES_LE:0", {miz|forall x y. x divides y ==> abs x <= abs y \/ y = &0
proof
  forall x y x'.
      y = x * x'
      ==> abs x <= abs x * abs x' \/ x = (&0 :int) \/ x' = (&0 :int) [sufficient]
  proof
    forall x y x'.
        y = x * x'
        ==> ~(x = (&0 :int)) /\ ~(x' = (&0 :int))
        ==> abs x <= abs x * abs x' [sufficient2]
    proof
      forall x y x'.
          y = x * x'
          ==> ~(x = (&0 :int)) /\ ~(x' = (&0 :int))
          ==> (&0 :int) <= abs x * (abs x' - &1) [sufficient3]
      proof
        let x y x' be int;
        assume y = x * x' [hyp];
        assume ~(x = &0) /\ ~(x' = &0) [hyp2];
        &0 <= abs x /\ &0 <= abs x' - &1 [sufficient4] by ASM_INT_ARITH_TAC, hyp, hyp2;
      qed by MATCH_MP_TAC INT_LE_MUL, sufficient4;
    qed by REWRITE_TAC [INT_ARITH `x:int <= x * y <=> &0 <= x * (y - &1)`], sufficient3;
  qed by REWRITE_TAC [TAUT `p \/ q \/ r <=> ~q /\ ~r ==> p`], sufficient2;
qed by SIMP_TAC [int_divides; LEFT_IMP_EXISTS_THM; INT_ABS_MUL; INT_ENTIRE], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Integer congruences.                                                      *)
(* ------------------------------------------------------------------------- *)

parse_as_prefix "mod";;
overload_interface ("mod",`int_mod:int->int->int->bool`);;

let int_mod = new_definition
  `(mod n) x y = n divides (x - y)`;;

let int_congruent = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) <=> ?d. x - y = n * d`,
  ("@binding:int.ml:1202:4:int_congruent:0", {miz|!(x:int) y n. ((x == y) (mod n) <=> (exists d. x - y = n * d)) by REWRITE_TAC [int_mod; cong; int_divides];
|miz}));;

let INT_CONG_IMP_EQ = Miz3_inline.prove
 (`!x y n:int. abs(x - y) < n /\ (x == y) (mod n) ==> x = y`,
  ("@binding:int.ml:1206:4:INT_CONG_IMP_EQ:0", {miz|!(x:int) y n. (abs (x - y) < n /\ (x == y) (mod n) ==> x = y)
proof
  forall x y n. abs (x - y) < n /\ n divides x - y ==> x = y [sufficient]
  proof
    let x y n be int;
    assume abs (x - y) < n /\ n divides x - y [hyp];
    abs (x - y) < n [part] by MESON_TAC, hyp;
    n divides x - y [part2] by MESON_TAC, hyp;
    abs n <= abs (x - y) \/ x - y = &0 [fact] by MATCH_MP INT_DIVIDES_LE, part2;
    abs n <= abs (x - y) \/ x - y = &0 ==> x = y [sufficient2] by ASM_INT_ARITH_TAC, part, part2;
  qed by MATCH_MP_TAC, sufficient2, fact;
qed by REWRITE_TAC [int_congruent; GSYM int_divides], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Integer coprimality.                                                      *)
(* ------------------------------------------------------------------------- *)

overload_interface("coprime",`int_coprime:int#int->bool`);;

let int_coprime = new_definition
 `!a b. coprime(a,b) <=> ?x y. a * x + b * y = &1`;;

(* ------------------------------------------------------------------------- *)
(* A tactic for simple divisibility/congruence/coprimality goals.            *)
(* ------------------------------------------------------------------------- *)

let INTEGER_TAC =
  let int_ty = `:int` in
  let INT_POLYEQ_CONV =
    GEN_REWRITE_CONV I [GSYM INT_SUB_0] THENC LAND_CONV INT_POLY_CONV in
  let ISOLATE_VARIABLE =
    let pth = INT_ARITH `!a x. a = &0 <=> x = x + a` in
    let is_defined v t =
      let mons = striplist(dest_binary "int_add") t in
      mem v mons && forall (fun m -> v = m || not(free_in v m)) mons in
    fun vars tm ->
      let th = INT_POLYEQ_CONV tm
      and th' = (SYM_CONV THENC INT_POLYEQ_CONV) tm in
      let v,th1 =
          try find (fun v -> is_defined v (lhand(rand(concl th)))) vars,th'
          with Failure _ ->
              find (fun v -> is_defined v (lhand(rand(concl th')))) vars,th in
      let th2 = TRANS th1 (SPECL [lhs(rand(concl th1)); v] pth) in
      CONV_RULE(RAND_CONV(RAND_CONV INT_POLY_CONV)) th2 in
  let UNWIND_POLYS_CONV tm =
    let vars,bod = strip_exists tm in
    let cjs = conjuncts bod in
    let th1 = tryfind (ISOLATE_VARIABLE vars) cjs in
    let eq = lhand(concl th1) in
    let bod' = list_mk_conj(eq::(subtract cjs [eq])) in
    let th2 = CONJ_ACI_RULE(mk_eq(bod,bod')) in
    let th3 = TRANS th2 (MK_CONJ th1 (REFL(rand(rand(concl th2))))) in
    let v = lhs(lhand(rand(concl th3))) in
    let vars' = (subtract vars [v]) @ [v] in
    let th4 = CONV_RULE(RAND_CONV(REWR_CONV UNWIND_THM2)) (MK_EXISTS v th3) in
    let IMP_RULE v v' =
     DISCH_ALL(itlist SIMPLE_CHOOSE v (itlist SIMPLE_EXISTS v' (ASSUME bod))) in
    let th5 = IMP_ANTISYM_RULE (IMP_RULE vars vars') (IMP_RULE vars' vars) in
    TRANS th5 (itlist MK_EXISTS (subtract vars [v]) th4) in
  let zero_tm = `&0` and one_tm = `&1` in
  let isolate_monomials =
    let mul_tm = `(int_mul)` and add_tm = `(int_add)`
    and neg_tm = `(int_neg)` in
    let dest_mul = dest_binop mul_tm
    and dest_add = dest_binop add_tm
    and mk_mul = mk_binop mul_tm
    and mk_add = mk_binop add_tm in
    let scrub_var v m =
      let ps = striplist dest_mul m in
      let ps' = subtract ps [v] in
      if ps' = [] then one_tm else end_itlist mk_mul ps' in
    let find_multipliers v mons =
      let mons1 = filter (fun m -> free_in v m) mons in
      let mons2 = map (scrub_var v) mons1 in
      if mons2 = [] then zero_tm else end_itlist mk_add mons2 in
    fun vars tm ->
      let cmons,vmons =
         partition (fun m -> intersect (frees m) vars = [])
                   (striplist dest_add tm) in
      let cofactors = map (fun v -> find_multipliers v vmons) vars
      and cnc = if cmons = [] then zero_tm
                else mk_comb(neg_tm,end_itlist mk_add cmons) in
      cofactors,cnc in
  let isolate_variables evs ps eq =
    let vars = filter (fun v -> vfree_in v eq) evs in
    let qs,p = isolate_monomials vars eq in
    let rs = filter (fun t -> type_of t = int_ty) (qs @ ps) in
    let rs = int_ideal_cofactors rs p in
    eq,zip (fst(chop_list(length qs) rs)) vars in
  let subst_in_poly i p = rhs(concl(INT_POLY_CONV (vsubst i p))) in
  let rec solve_idealism evs ps eqs =
    if evs = [] then [] else
    let eq,cfs = tryfind (isolate_variables evs ps) eqs in
    let evs' = subtract evs (map snd cfs)
    and eqs' = map (subst_in_poly cfs) (subtract eqs [eq]) in
    cfs @ solve_idealism evs' ps eqs' in
  let rec GENVAR_EXISTS_CONV tm =
    if not(is_exists tm) then REFL tm else
    let ev,bod = dest_exists tm in
    let gv = genvar(type_of ev) in
    (GEN_ALPHA_CONV gv THENC BINDER_CONV GENVAR_EXISTS_CONV) tm in
  let EXISTS_POLY_TAC (asl,w as gl) =
    let evs,bod = strip_exists w
    and ps = mapfilter (check (fun t -> type_of t = int_ty) o
                        lhs o concl o snd) asl in
    let cfs = solve_idealism evs ps (map lhs (conjuncts bod)) in
    (MAP_EVERY EXISTS_TAC(map (fun v -> rev_assocd v cfs zero_tm) evs) THEN
     REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING) gl in
  let SCRUB_NEQ_TAC = MATCH_MP_TAC o MATCH_MP (MESON[]
    `~(x = y) ==> x = y \/ p ==> p`) in
  REWRITE_TAC[int_coprime; int_congruent; int_divides] THEN
  REPEAT(STRIP_TAC ORELSE EQ_TAC) THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM;
              LEFT_OR_EXISTS_THM; RIGHT_OR_EXISTS_THM] THEN
  CONV_TAC(REPEATC UNWIND_POLYS_CONV) THEN
  REPEAT(FIRST_X_ASSUM SCRUB_NEQ_TAC) THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM;
              LEFT_OR_EXISTS_THM; RIGHT_OR_EXISTS_THM] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SYM)) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_POLYEQ_CONV) THEN
  REWRITE_TAC[GSYM INT_ENTIRE;
              TAUT `a \/ (b /\ c) <=> (a \/ b) /\ (a \/ c)`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  REPEAT DISCH_TAC THEN CONV_TAC GENVAR_EXISTS_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_POLYEQ_CONV) THEN EXISTS_POLY_TAC;;

let INTEGER_RULE tm = prove(tm,INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* More div and rem properties.                                              *)
(* ------------------------------------------------------------------------- *)

let INT_DIVMOD_UNIQ = Miz3_inline.prove
 (`!m n q r. m = q * n + r /\ &0 <= r /\ r < abs n
             ==> m div n = q /\ m rem n = r`,
  ("@binding:int.ml:1331:4:INT_DIVMOD_UNIQ:0", {miz|!(m:int) (n:int) (q:int) (r:int).
    (m:int) =
    (int_add:int->int->int) ((int_mul:int->int->int) (q:int) (n:int))
    (r:int) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
    (int_lt:int->int->bool) (r:int) ((int_abs:int->int) (n:int))
    ==> (m:int) div (n:int) = (q:int) /\ (m:int) rem (n:int) = (r:int) [1]
proof
  !(q:int) (m:int) (n:int) (r:int).
      (m:int) =
      (int_add:int->int->int) ((int_mul:int->int->int) (q:int) (n:int))
      (r:int) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) /\
      (int_lt:int->int->bool) (r:int) ((int_abs:int->int) (n:int))
      ==> (m:int) div (n:int) = (q:int) /\
          (m:int) rem (n:int) = (r:int) [2]
  proof
    let q m n r be int;
    (int_lt:int->int->bool) (r:int) ((int_abs:int->int) (n:int))
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int)
    ==> (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) (q:int) (n:int))
        (r:int)
    ==> (m:int) div (n:int) = (q:int) /\ (m:int) rem (n:int) = (r:int) [3]
    proof
      assume (int_lt:int->int->bool) (r:int)
             ((int_abs:int->int) (n:int)) [4];
      assume (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int) [5];
      assume (m:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (q:int) (n:int))
             (r:int) [6];
      ~((n:int) = (int_of_num:num->int)0) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),6,5,4;
      (int_lt:int->int->bool) ((m:int) rem (n:int))
      ((int_abs:int->int) (n:int))
      ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((m:int) rem (n:int))
      ==> (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
          ((m:int) rem (n:int))
      ==> (m:int) div (n:int) = (q:int) /\
          (m:int) rem (n:int) = (r:int) [8]
      proof
        assume (int_lt:int->int->bool) ((m:int) rem (n:int))
               ((int_abs:int->int) (n:int)) [9];
        assume (int_le:int->int->bool) ((int_of_num:num->int)0)
               ((m:int) rem (n:int)) [10];
        assume (m:int) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
               ((m:int) rem (n:int)) [11];
        (m:int) div (n:int) = (q:int)
        ==> (m:int) div (n:int) = (q:int) /\
            (m:int) rem (n:int) = (r:int) [12]
        proof
          assume (m:int) div (n:int) = (q:int) [13];
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (q:int) (n:int))
          (r:int)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int)
          ==> (int_lt:int->int->bool) (r:int)
              ((int_abs:int->int) (n:int))
          ==> (m:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
              ((m:int) rem (n:int))
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
              ((m:int) rem (n:int))
          ==> (int_lt:int->int->bool) ((m:int) rem (n:int))
              ((int_abs:int->int) (n:int))
          ==> (m:int) div (n:int) = (q:int)
          ==> (m:int) div (n:int) = (q:int) /\
              (m:int) rem (n:int) = (r:int) [14] from CONV_TAC INT_RING;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,5,4,11,10,9,13,14;
        ~((m:int) div (n:int) = (q:int))
        ==> (m:int) div (n:int) = (q:int) /\
            (m:int) rem (n:int) = (r:int) [15]
        proof
          assume ~((m:int) div (n:int) = (q:int)) [16];
          (int_lt:int->int->bool)
          ((int_abs:int->int)
          ((int_sub:int->int->int) ((m:int) rem (n:int)) (r:int)))
          ((int_abs:int->int) (n:int)) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),6,5,4,11,10,9,16;
          (int_le:int->int->bool) ((int_of_num:num->int)1)
          ((int_abs:int->int)
          ((int_sub:int->int->int) (q:int) ((m:int) div (n:int)))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_abs:int->int) (n:int)) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_INT_ARITH_TAC),6,5,4,11,10,9,16;
          (int_le:int->int->bool)
          ((int_mul:int->int->int) ((int_of_num:num->int)1)
          ((int_abs:int->int) (n:int)))
          ((int_mul:int->int->int)
           ((int_abs:int->int)
           ((int_sub:int->int->int) (q:int) ((m:int) div (n:int))))
          ((int_abs:int->int) (n:int))) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_LE_RMUL),6,5,4,11,10,9,16,18;
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (q:int) (n:int))
          (r:int)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (r:int)
          ==> (int_lt:int->int->bool) (r:int)
              ((int_abs:int->int) (n:int))
          ==> (m:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
              ((m:int) rem (n:int))
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
              ((m:int) rem (n:int))
          ==> (int_lt:int->int->bool) ((m:int) rem (n:int))
              ((int_abs:int->int) (n:int))
          ==> ~((m:int) div (n:int) = (q:int))
          ==> (int_sub:int->int->int) ((m:int) rem (n:int)) (r:int) =
              (int_mul:int->int->int)
              ((int_sub:int->int->int) (q:int) ((m:int) div (n:int)))
              (n:int) [20] from CONV_TAC INT_RING;
          (int_sub:int->int->int) ((m:int) rem (n:int)) (r:int) =
          (int_mul:int->int->int)
          ((int_sub:int->int->int) (q:int) ((m:int) div (n:int)))
          (n:int) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,5,4,11,10,9,16,20;
          (int_abs:int->int)
          ((int_sub:int->int->int) ((m:int) rem (n:int)) (r:int)) =
          (int_abs:int->int)
          ((int_mul:int->int->int)
           ((int_sub:int->int->int) (q:int) ((m:int) div (n:int)))
          (n:int)) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,11,10,9,16,21;
          (int_le:int->int->bool)
          ((int_mul:int->int->int) ((int_of_num:num->int)1)
          ((int_abs:int->int) (n:int)))
          ((int_mul:int->int->int)
           ((int_abs:int->int)
           ((int_sub:int->int->int) (q:int) ((m:int) div (n:int))))
          ((int_abs:int->int) (n:int))) /\
          (int_abs:int->int)
          ((int_sub:int->int->int) ((m:int) rem (n:int)) (r:int)) =
          (int_abs:int->int)
          ((int_mul:int->int->int)
           ((int_sub:int->int->int) (q:int) ((m:int) div (n:int)))
          (n:int)) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,11,10,9,16,19,22;
          ~(int_lt:int->int->bool)
           ((int_abs:int->int)
           ((int_sub:int->int->int) ((m:int) rem (n:int)) (r:int)))
           ((int_abs:int->int) (n:int)) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (INT_ARITH
     (parse_term
        "&1 * abs n <= abs(q - m div n) * abs n /\\\n    abs(m rem n - r) = abs((q - m div n) * n)\n    ==> ~(abs(m rem n - r) < abs n)"))),6,5,4,11,10,9,16,23;
          (int_lt:int->int->bool)
          ((int_abs:int->int)
          ((int_sub:int->int->int) ((m:int) rem (n:int)) (r:int)))
          ((int_abs:int->int) (n:int))
          ==> (m:int) div (n:int) = (q:int) /\
              (m:int) rem (n:int) = (r:int) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~p ==> p ==> q"))),6,5,4,11,10,9,16,24;
          (m:int) div (n:int) = (q:int) /\
          (m:int) rem (n:int) = (r:int) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "abs(m rem n - r) < abs n") MP_TAC),6,5,4,11,10,9,16,17,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,11,10,9,16,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m div n = q")),6,5,4,11,10,9,12,15;
      ~((n:int) = (int_of_num:num->int)0)
      ==> (m:int) div (n:int) = (q:int) /\
          (m:int) rem (n:int) = (r:int) [27] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) STRIP_ASSUME_TAC (SPEC (parse_term "m:int")))
     (MATCH_MP INT_DIVISION))),6,5,4,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~((n:int) = (int_of_num:num->int)0)") MP_TAC),6,5,4,7,27;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_DIV_UNIQ = Miz3_inline.prove
 (`!m n q r. m = q * n + r /\ &0 <= r /\ r < abs n
             ==> m div n = q`,
  ("@binding:int.ml:1349:4:INT_DIV_UNIQ:0", {miz|forall m n q r. m = q * n + r /\ &0 <= r /\ r < abs n ==> m div n = q by MESON_TAC [INT_DIVMOD_UNIQ];
|miz}));;

let INT_REM_UNIQ = Miz3_inline.prove
 (`!m n q r. m = q * n + r /\ &0 <= r /\ r < abs n
             ==> m rem n = r`,
    ("@binding:int.ml:1354:4:INT_REM_UNIQ:0", {miz|forall m n q r. m = q * n + r /\ &0 <= r /\ r < abs n ==> m rem n = r by MESON_TAC [INT_DIVMOD_UNIQ];
|miz}));;

let INT_DIV_LT,INT_REM_LT = ((Miz3_inline.theorem "@binding:int.ml:1359:4:INT_DIV_LT:0" {miz|!(m:int) (n:int).
    (~((n:int) = (int_of_num:num->int)0)
     ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
    (int_lt:int->int->bool) (m:int) (n:int)
    ==> (m:int) div (n:int) = (int_of_num:num->int)0 [1]
proof
  !(n:int) (m:int).
      ((~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
      ((~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) rem (n:int) = (m:int)) [2]
  proof
    let n m be int;
    (n:int) = (int_of_num:num->int)0
    ==> ((~((n:int) = (int_of_num:num->int)0)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
         (int_lt:int->int->bool) (m:int) (n:int)
         ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
        ((~((n:int) = (int_of_num:num->int)0)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
         (int_lt:int->int->bool) (m:int) (n:int)
         ==> (m:int) rem (n:int) = (m:int)) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> ((~((n:int) = (int_of_num:num->int)0)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
         (int_lt:int->int->bool) (m:int) (n:int)
         ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
        ((~((n:int) = (int_of_num:num->int)0)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
         (int_lt:int->int->bool) (m:int) (n:int)
         ==> (m:int) rem (n:int) = (m:int)) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (int_lt:int->int->bool) (m:int) (n:int)
      ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)
      ==> (m:int) div (n:int) = (int_of_num:num->int)0 /\
          (m:int) rem (n:int) = (m:int) [7]
      proof
        assume (int_lt:int->int->bool) (m:int) (n:int) [8];
        assume (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) [9];
        (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((int_of_num:num->int)0) (n:int))
        (m:int) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
        (int_lt:int->int->bool) (m:int) ((int_abs:int->int) (n:int)) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),6,9,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,9,8,10;
      (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
      (int_lt:int->int->bool) (m:int) (n:int)
      ==> (m:int) div (n:int) = (int_of_num:num->int)0 /\
          (m:int) rem (n:int) = (m:int) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) rem (n:int) = (m:int)) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "(p ==> q) /\\ (p ==> r) <=> p ==> q /\\ r")]),6,11;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0]),6,12;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
  !(m:int) (n:int).
      ((~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
      ((~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) rem (n:int) = (m:int)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (!(m:int) (n:int).
       (~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
  (!(m:int) (n:int).
       (~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) rem (n:int) = (m:int)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),13;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. (~(n = &0) ==> &0 <= m) /\\ m < n ==> m div n = &0) /\\\n   (!m n. (~(n = &0) ==> &0 <= m) /\\ m < n ==> m rem n = m)") (ACCEPT_TAC o CONJUNCT1)),14;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1359:15:INT_REM_LT:0" {miz|!(m:int) (n:int).
    (~((n:int) = (int_of_num:num->int)0)
     ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
    (int_lt:int->int->bool) (m:int) (n:int)
    ==> (m:int) rem (n:int) = (m:int) [1]
proof
  !(n:int) (m:int).
      ((~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
      ((~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) rem (n:int) = (m:int)) [2]
  proof
    let n m be int;
    (n:int) = (int_of_num:num->int)0
    ==> ((~((n:int) = (int_of_num:num->int)0)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
         (int_lt:int->int->bool) (m:int) (n:int)
         ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
        ((~((n:int) = (int_of_num:num->int)0)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
         (int_lt:int->int->bool) (m:int) (n:int)
         ==> (m:int) rem (n:int) = (m:int)) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> ((~((n:int) = (int_of_num:num->int)0)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
         (int_lt:int->int->bool) (m:int) (n:int)
         ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
        ((~((n:int) = (int_of_num:num->int)0)
          ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
         (int_lt:int->int->bool) (m:int) (n:int)
         ==> (m:int) rem (n:int) = (m:int)) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (int_lt:int->int->bool) (m:int) (n:int)
      ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)
      ==> (m:int) div (n:int) = (int_of_num:num->int)0 /\
          (m:int) rem (n:int) = (m:int) [7]
      proof
        assume (int_lt:int->int->bool) (m:int) (n:int) [8];
        assume (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) [9];
        (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((int_of_num:num->int)0) (n:int))
        (m:int) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
        (int_lt:int->int->bool) (m:int) ((int_abs:int->int) (n:int)) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),6,9,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,9,8,10;
      (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
      (int_lt:int->int->bool) (m:int) (n:int)
      ==> (m:int) div (n:int) = (int_of_num:num->int)0 /\
          (m:int) rem (n:int) = (m:int) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (m:int) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) rem (n:int) = (m:int)) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "(p ==> q) /\\ (p ==> r) <=> p ==> q /\\ r")]),6,11;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0]),6,12;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
  !(m:int) (n:int).
      ((~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
      ((~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) rem (n:int) = (m:int)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (!(m:int) (n:int).
       (~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) div (n:int) = (int_of_num:num->int)0) /\
  (!(m:int) (n:int).
       (~((n:int) = (int_of_num:num->int)0)
        ==> (int_le:int->int->bool) ((int_of_num:num->int)0) (m:int)) /\
       (int_lt:int->int->bool) (m:int) (n:int)
       ==> (m:int) rem (n:int) = (m:int)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),13;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. (~(n = &0) ==> &0 <= m) /\\ m < n ==> m div n = &0) /\\\n   (!m n. (~(n = &0) ==> &0 <= m) /\\ m < n ==> m rem n = m)") (ACCEPT_TAC o CONJUNCT2)),14;
|miz}));;

let INT_DIV_RNEG,INT_REM_RNEG = ((Miz3_inline.theorem "@binding:int.ml:1367:4:INT_DIV_RNEG:0" {miz|!(m:int) (n:int).
    (m:int) div (int_neg:int->int) (n:int) =
    (int_neg:int->int) ((m:int) div (n:int)) [1]
proof
  !(m:int) (n:int).
      (m:int) div (int_neg:int->int) (n:int) =
      (int_neg:int->int) ((m:int) div (n:int)) /\
      (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [2]
  proof
    let m n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (m:int) div (int_neg:int->int) (n:int) =
        (int_neg:int->int) ((m:int) div (n:int)) /\
        (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; INT_NEG_0]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (m:int) div (int_neg:int->int) (n:int) =
        (int_neg:int->int) ((m:int) div (n:int)) /\
        (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (~((n:int) = (int_of_num:num->int)0)
       ==> (m:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
           ((m:int) rem (n:int)) /\
           (int_le:int->int->bool) ((int_of_num:num->int)0)
           ((m:int) rem (n:int)) /\
           (int_lt:int->int->bool) ((m:int) rem (n:int))
           ((int_abs:int->int) (n:int)))
      ==> (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_neg:int->int) ((m:int) div (n:int)))
          ((int_neg:int->int) (n:int)))
          ((m:int) rem (n:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((m:int) rem (n:int)) /\
          (int_lt:int->int->bool) ((m:int) rem (n:int))
          ((int_abs:int->int) ((int_neg:int->int) (n:int))) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),6;
      (m:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       ((int_neg:int->int) ((m:int) div (n:int)))
      ((int_neg:int->int) (n:int)))
      ((m:int) rem (n:int)) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((m:int) rem (n:int)) /\
      (int_lt:int->int->bool) ((m:int) rem (n:int))
      ((int_abs:int->int) ((int_neg:int->int) (n:int))) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "m:int"; parse_term "n:int"] INT_DIVISION)),6,7;
      (m:int) div (int_neg:int->int) (n:int) =
      (int_neg:int->int) ((m:int) div (n:int)) /\
      (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; INT_NEG_0]),6,9;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
  (!(m:int) (n:int).
       (m:int) div (int_neg:int->int) (n:int) =
       (int_neg:int->int) ((m:int) div (n:int))) /\
  (!(m:int) (n:int).
       (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. m div (--n) = --(m div n)) /\\\n   (!m n. m rem (--n) = m rem n)") (ACCEPT_TAC o CONJUNCT1)),10;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1367:17:INT_REM_RNEG:0" {miz|!(m:int) (n:int).
    (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [1]
proof
  !(m:int) (n:int).
      (m:int) div (int_neg:int->int) (n:int) =
      (int_neg:int->int) ((m:int) div (n:int)) /\
      (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [2]
  proof
    let m n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (m:int) div (int_neg:int->int) (n:int) =
        (int_neg:int->int) ((m:int) div (n:int)) /\
        (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; INT_NEG_0]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (m:int) div (int_neg:int->int) (n:int) =
        (int_neg:int->int) ((m:int) div (n:int)) /\
        (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (~((n:int) = (int_of_num:num->int)0)
       ==> (m:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
           ((m:int) rem (n:int)) /\
           (int_le:int->int->bool) ((int_of_num:num->int)0)
           ((m:int) rem (n:int)) /\
           (int_lt:int->int->bool) ((m:int) rem (n:int))
           ((int_abs:int->int) (n:int)))
      ==> (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_neg:int->int) ((m:int) div (n:int)))
          ((int_neg:int->int) (n:int)))
          ((m:int) rem (n:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((m:int) rem (n:int)) /\
          (int_lt:int->int->bool) ((m:int) rem (n:int))
          ((int_abs:int->int) ((int_neg:int->int) (n:int))) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),6;
      (m:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       ((int_neg:int->int) ((m:int) div (n:int)))
      ((int_neg:int->int) (n:int)))
      ((m:int) rem (n:int)) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((m:int) rem (n:int)) /\
      (int_lt:int->int->bool) ((m:int) rem (n:int))
      ((int_abs:int->int) ((int_neg:int->int) (n:int))) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "m:int"; parse_term "n:int"] INT_DIVISION)),6,7;
      (m:int) div (int_neg:int->int) (n:int) =
      (int_neg:int->int) ((m:int) div (n:int)) /\
      (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; INT_NEG_0]),6,9;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
  (!(m:int) (n:int).
       (m:int) div (int_neg:int->int) (n:int) =
       (int_neg:int->int) ((m:int) div (n:int))) /\
  (!(m:int) (n:int).
       (m:int) rem (int_neg:int->int) (n:int) = (m:int) rem (n:int)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. m div (--n) = --(m div n)) /\\\n   (!m n. m rem (--n) = m rem n)") (ACCEPT_TAC o CONJUNCT2)),10;
|miz}));;

let INT_REM_RABS = Miz3_inline.prove
 (`!x y. x rem (abs y) = x rem y`,
  ("@binding:int.ml:1377:4:INT_REM_RABS:0", {miz|forall x y. x rem abs y = x rem y by REWRITE_TAC [FORALL_INT_CASES; INT_ABS_NEG; INT_REM_RNEG; INT_ABS_NUM];
|miz}));;

let INT_REM_REM = Miz3_inline.prove
 (`!m n. (m rem n) rem n = m rem n`,
  ("@binding:int.ml:1381:4:INT_REM_REM:0", {miz|forall m n. m rem n rem n = m rem n
proof
  let m n be int;
  cases;
  suppose n = &0 [case_hyp];
  qed by ASM_REWRITE_TAC [INT_REM_0], case_hyp;
  suppose ~(n = &0) [case_hyp2];
    exists q. m rem n = q * n + m rem n /\ &0 <= m rem n /\ m rem n < abs n [sufficient]
    proof
      take (&0 :int);
    qed by (REWRITE_TAC [INT_MUL_LZERO; INT_ADD_LID] THEN ASM_MESON_TAC [INT_DIVISION]), case_hyp2;
  qed by MATCH_MP_TAC INT_REM_UNIQ, sufficient;
end;
|miz}));;

let INT_REM_EQ = Miz3_inline.prove
 (`!m n p. m rem p = n rem p <=> (m == n) (mod p)`,
  ("@binding:int.ml:1389:4:INT_REM_EQ:0", {miz|forall m n p. m rem p = n rem p <=> (m == n) (mod p)
proof
  let m n p be int;
  m rem p = n rem p <=> (exists d. m - n = p * d) [sufficient]
  proof
    now [forward]
      assume m rem p = n rem p [hyp];
      thus exists d. m - n = p * d
      proof
        take m div p - n div p;
        n div p * p + n rem p = n
        ==> m div p * p + m rem p = m
        ==> m - n = p * (m div p - n div p) [sufficient3] by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_RING), hyp;
        m div p * p + m rem p = m ==> m - n = p * (m div p - n div p) [sufficient2] by MP_TAC (SPECL [`n:int`; `p:int`] INT_DIVISION_SIMP), hyp, sufficient3;
      qed by MP_TAC (SPECL [`m:int`; `p:int`] INT_DIVISION_SIMP), hyp, sufficient2;
    end;
    (exists d. m - n = p * d) ==> m rem p = n rem p [backward]
    proof
      forall d. m = p * d + n ==> m rem p = n rem p [sufficient4]
      proof
        let d be int;
        (p * d + n) rem p = n rem p [sufficient5]
        proof
          cases;
          suppose p = &0 [case_hyp];
          qed by ASM_REWRITE_TAC [INT_REM_0; INT_MUL_LZERO; INT_ADD_LID], case_hyp;
          suppose ~(p = &0) [case_hyp2];
            exists q.
                p * d + n = q * p + n rem p /\ &0 <= n rem p /\ n rem p < abs p [sufficient6]
            proof
              take n div p + d;
              (~(p = &0)
               ==> n = n div p * p + n rem p /\ &0 <= n rem p /\ n rem p < abs p)
              ==> p * d + n = (n div p + d) * p + n rem p /\
                  &0 <= n rem p /\
                  n rem p < abs p [sufficient7] by (ASM_SIMP_TAC [] THEN CONV_TAC INT_RING), case_hyp2;
            qed by MP_TAC (SPECL [`n:int`; `p:int`] INT_DIVISION), case_hyp2, sufficient7;
          qed by MATCH_MP_TAC INT_REM_UNIQ, sufficient6;
        end;
      qed by DISCH_THEN SUBST1_TAC, sufficient5;
    qed by REWRITE_TAC [LEFT_IMP_EXISTS_THM; INT_EQ_SUB_RADD], sufficient4;
  qed by EQ_TAC, forward, backward;
qed by REWRITE_TAC [int_congruent], sufficient;
|miz}));;

let INT_DIV_ZERO,INT_REM_ZERO = ((Miz3_inline.theorem "@binding:int.ml:1405:4:INT_DIV_ZERO:0" {miz|!(n:int). (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 [1]
proof
  !(n:int).
      (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 /\
      (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [2]
  proof
    let n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 /\
        (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 /\
        (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (int_of_num:num->int)0 =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)0) (n:int))
      ((int_of_num:num->int)0) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) (n:int)) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),6;
      (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 /\
      (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0]),6,8;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
  (!(n:int).
       (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0) /\
  (!(n:int).
       (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "(!n. &0 div n = &0) /\\ (!n. &0 rem n = &0)") (ACCEPT_TAC o CONJUNCT1)),9;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1405:17:INT_REM_ZERO:0" {miz|!(n:int). (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [1]
proof
  !(n:int).
      (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 /\
      (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [2]
  proof
    let n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 /\
        (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 /\
        (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (int_of_num:num->int)0 =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)0) (n:int))
      ((int_of_num:num->int)0) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) (n:int)) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),6;
      (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0 /\
      (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0]),6,8;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
  (!(n:int).
       (int_of_num:num->int)0 div (n:int) = (int_of_num:num->int)0) /\
  (!(n:int).
       (int_of_num:num->int)0 rem (n:int) = (int_of_num:num->int)0) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "(!n. &0 div n = &0) /\\ (!n. &0 rem n = &0)") (ACCEPT_TAC o CONJUNCT2)),9;
|miz}));;

let INT_REM_EQ_0 = Miz3_inline.prove
 (`!m n. m rem n = &0 <=> n divides m`,
  ("@binding:int.ml:1412:4:INT_REM_EQ_0:0", {miz|forall m n. m rem n = &0 <=> n divides m
proof
  let m n be int;
  m rem n = &0 rem n <=> n divides m [sufficient] by (REWRITE_TAC [INT_REM_EQ] THEN CONV_TAC INTEGER_RULE);
qed by SUBST1_TAC (SYM (SPEC `n:int` INT_REM_ZERO)), sufficient;
|miz}));;

let INT_MUL_DIV_EQ = Miz3_inline.prove
 (`(!m n. n * m div n = m <=> n divides m) /\
   (!m n. m div n * n = m <=> n divides m)`,
  ("@binding:int.ml:1418:4:INT_MUL_DIV_EQ:0", {miz|(forall m n. n * m div n = m <=> n divides m) /\
(forall m n. m div n * n = m <=> n divides m)
proof
  forall m n.
      (n * m div n = m <=> n divides m) /\
      (m div n * n = m <=> n divides m) [sufficient]
  proof
    let m n be int;
    m div n * n + m rem n = m
    ==> (n * m div n = m <=> n divides m) /\
        (m div n * n = m <=> n divides m) [sufficient2] by (REWRITE_TAC [GSYM INT_REM_EQ_0] THEN CONV_TAC INT_RING);
  qed by MP_TAC (SPECL [`m:int`; `n:int`] INT_DIVISION_SIMP), sufficient2;
qed by REWRITE_TAC [AND_FORALL_THM], sufficient;
|miz}));;

let INT_CONG_LREM = Miz3_inline.prove
 (`!x y n. (x rem n == y) (mod n) <=> (x == y) (mod n)`,
  ("@binding:int.ml:1425:4:INT_CONG_LREM:0", {miz|forall x y n. (x rem n == y) (mod n) <=> (x == y) (mod n) by REWRITE_TAC [GSYM INT_REM_EQ; INT_REM_REM];
|miz}));;

let INT_CONG_RREM = Miz3_inline.prove
 (`!x y n. (x == y rem n) (mod n) <=> (x == y) (mod n)`,
  ("@binding:int.ml:1429:4:INT_CONG_RREM:0", {miz|forall x y n. (x == y rem n) (mod n) <=> (x == y) (mod n) by REWRITE_TAC [GSYM INT_REM_EQ; INT_REM_REM];
|miz}));;

let INT_REM_MOD_SELF = Miz3_inline.prove
 (`!m n. (m rem n == m) (mod n)`,
  ("@binding:int.ml:1433:4:INT_REM_MOD_SELF:0", {miz|forall m n. (m rem n == m) (mod n) by (REWRITE_TAC [INT_CONG_LREM] THEN CONV_TAC INTEGER_RULE);
|miz}));;

let INT_REM_REM_MUL = Miz3_inline.prove
 (`(!m n p. m rem (n * p) rem n = m rem n) /\
   (!m n p. m rem (n * p) rem p = m rem p)`,
  ("@binding:int.ml:1437:4:INT_REM_REM_MUL:0", {miz|(forall m n p. m rem (n * p) rem n = m rem n) /\
(forall m n p. m rem (n * p) rem p = m rem p)
proof
  now [first]
    let p m n be int;
    thus m rem (n * p) rem n = m rem n
    proof
      (m rem (n * p) == m) (mod n) [sufficient] by (MP_TAC (ISPECL [`m:int`; `n * p:int`] INT_REM_MOD_SELF) THEN CONV_TAC INTEGER_RULE);
    qed by REWRITE_TAC [INT_REM_EQ], sufficient;
  end;
  now [second]
    let n m p be int;
    thus m rem (n * p) rem p = m rem p
    proof
      (m rem (n * p) == m) (mod p) [sufficient2] by (MP_TAC (ISPECL [`m:int`; `n * p:int`] INT_REM_MOD_SELF) THEN CONV_TAC INTEGER_RULE);
    qed by REWRITE_TAC [INT_REM_EQ], sufficient2;
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}));;

let INT_CONG_SOLVE_BOUNDS = Miz3_inline.prove
 (`!a n:int. ~(n = &0) ==> ?x. &0 <= x /\ x < abs n /\ (x == a) (mod n)`,
  ("@binding:int.ml:1445:4:INT_CONG_SOLVE_BOUNDS:0", {miz|!(a:int) n. (~(n = &0) ==> (exists x. &0 <= x /\ x < abs n /\ (x == a) (mod n))) by MESON_TAC [INT_DIVISION; INT_REM_MOD_SELF];
|miz}));;

let INT_NEG_REM = Miz3_inline.prove
 (`!n p. --(n rem p) rem p = --n rem p`,
  ("@binding:int.ml:1449:4:INT_NEG_REM:0", {miz|forall n p. --(n rem p) rem p = --n rem p
proof
  let n p be int;
  (n rem p == n) (mod p) [sufficient2] by REWRITE_TAC [INT_REM_MOD_SELF];
  (--(n rem p) == --n) (mod p) [sufficient] by MATCH_MP_TAC
    (INTEGER_RULE `(a:int == b) (mod n) ==> (--a == --b) (mod n)`), sufficient2;
qed by REWRITE_TAC [INT_REM_EQ], sufficient;
|miz}));;

let INT_ADD_REM = Miz3_inline.prove
 (`!m n p. (m rem p + n rem p) rem p = (m + n) rem p`,
  ("@binding:int.ml:1456:4:INT_ADD_REM:0", {miz|forall m n p. (m rem p + n rem p) rem p = (m + n) rem p
proof
  let m n p be int;
  (m rem p == m) (mod p) /\ (n rem p == n) (mod p) [sufficient2] by REWRITE_TAC [INT_REM_MOD_SELF];
  (m rem p + n rem p == m + n) (mod p) [sufficient] by MATCH_MP_TAC
    (INTEGER_RULE
       `(x:int == x') (mod n) /\ (y == y') (mod n)
      ==> (x + y == x' + y') (mod n)`), sufficient2;
qed by REWRITE_TAC [INT_REM_EQ], sufficient;
|miz}));;

let INT_SUB_REM = Miz3_inline.prove
 (`!m n p. (m rem p - n rem p) rem p = (m - n) rem p`,
  ("@binding:int.ml:1463:4:INT_SUB_REM:0", {miz|forall m n p. (m rem p - n rem p) rem p = (m - n) rem p
proof
  let m n p be int;
  (m rem p == m) (mod p) /\ (n rem p == n) (mod p) [sufficient2] by REWRITE_TAC [INT_REM_MOD_SELF];
  (m rem p - n rem p == m - n) (mod p) [sufficient] by MATCH_MP_TAC
    (INTEGER_RULE
       `(x:int == x') (mod n) /\ (y == y') (mod n)
      ==> (x - y == x' - y') (mod n)`), sufficient2;
qed by REWRITE_TAC [INT_REM_EQ], sufficient;
|miz}));;

let INT_MUL_REM = Miz3_inline.prove
 (`!m n p. (m rem p * n rem p) rem p = (m * n) rem p`,
  ("@binding:int.ml:1470:4:INT_MUL_REM:0", {miz|forall m n p. (m rem p * n rem p) rem p = (m * n) rem p
proof
  let m n p be int;
  (m rem p == m) (mod p) /\ (n rem p == n) (mod p) [sufficient2] by REWRITE_TAC [INT_REM_MOD_SELF];
  (m rem p * n rem p == m * n) (mod p) [sufficient] by MATCH_MP_TAC
    (INTEGER_RULE
       `(x:int == x') (mod n) /\ (y == y') (mod n)
      ==> (x * y == x' * y') (mod n)`), sufficient2;
qed by REWRITE_TAC [INT_REM_EQ], sufficient;
|miz}));;

let INT_POW_REM = Miz3_inline.prove
 (`!m n p. ((m rem p) pow n) rem p = (m pow n) rem p`,
  ("@binding:int.ml:1477:4:INT_POW_REM:0", {miz|forall m n p. (m rem p) pow n rem p = m pow n rem p
proof
  let m be int;
  forall p. (m rem p) pow 0 rem p = m pow 0 rem p [base] by REWRITE_TAC [INT_POW];
  now [step]
    let n be num;
    assume forall p. (m rem p) pow n rem p = m pow n rem p [hyp];
    thus forall p. (m rem p) pow SUC n rem p = m pow SUC n rem p
    proof
      forall p. (m rem p * (m rem p) pow n) rem p = (m * m pow n) rem p [sufficient]
      proof
        let p be int;
        (m rem p rem p * m pow n rem p) rem p = (m * m pow n) rem p [sufficient3] by (REWRITE_TAC [INT_REM_REM] THEN REWRITE_TAC [INT_MUL_REM]), hyp;
        (m rem p rem p * (m rem p) pow n rem p) rem p = (m * m pow n) rem p [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
      qed by GEN_REWRITE_TAC LAND_CONV [GSYM INT_MUL_REM], hyp, sufficient2;
    qed by REWRITE_TAC [INT_POW], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let INT_OF_NUM_DIV,INT_OF_NUM_REM = ((Miz3_inline.theorem "@binding:int.ml:1484:4:INT_OF_NUM_DIV:0" {miz|!(m:num) (n:num).
    (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
    (int_of_num:num->int)((m:num) DIV (n:num)) [1]
proof
  !(m:num) (n:num).
      (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
      (int_of_num:num->int)((m:num) DIV (n:num)) /\
      (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
      (int_of_num:num->int)((m:num) MOD (n:num)) [2]
  proof
    let m n be num;
    (n:num) = 0
    ==> (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
        (int_of_num:num->int)((m:num) DIV (n:num)) /\
        (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
        (int_of_num:num->int)((m:num) MOD (n:num)) [3]
    proof
      assume (n:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; DIV_ZERO; MOD_ZERO]),4;
    ~((n:num) = 0)
    ==> (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
        (int_of_num:num->int)((m:num) DIV (n:num)) /\
        (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
        (int_of_num:num->int)((m:num) MOD (n:num)) [5]
    proof
      assume ~((n:num) = 0) [6];
      (m:num) = (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) /\
      (m:num) MOD (n:num) < (n:num) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIVISION),6,6;
      (int_of_num:num->int)(m:num) =
      (int_of_num:num->int)((m:num) DIV (n:num) * (n:num) +
                            (m:num) MOD (n:num)) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)((m:num) MOD (n:num))) /\
      (int_lt:int->int->bool)
      ((int_of_num:num->int)((m:num) MOD (n:num)))
      ((int_of_num:num->int)(n:num)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_POS; INT_OF_NUM_EQ; INT_OF_NUM_LT]),6,7;
      (int_of_num:num->int)(m:num) =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       ((int_of_num:num->int)((m:num) DIV (n:num)))
      ((int_of_num:num->int)(n:num)))
      ((int_of_num:num->int)((m:num) MOD (n:num))) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)((m:num) MOD (n:num))) /\
      (int_lt:int->int->bool)
      ((int_of_num:num->int)((m:num) MOD (n:num)))
      ((int_abs:int->int) ((int_of_num:num->int)(n:num))) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_ABS_NUM]),6,8;
      (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
      (int_of_num:num->int)((m:num) DIV (n:num)) /\
      (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
      (int_of_num:num->int)((m:num) MOD (n:num)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; DIV_ZERO; MOD_ZERO]),6,10;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
  (!(m:num) (n:num).
       (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
       (int_of_num:num->int)((m:num) DIV (n:num))) /\
  (!(m:num) (n:num).
       (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
       (int_of_num:num->int)((m:num) MOD (n:num))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. &m div &n = &(m DIV n)) /\\\n   (!m n. &m rem &n = &(m MOD n))") (ACCEPT_TAC o CONJUNCT1)),11;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1484:19:INT_OF_NUM_REM:0" {miz|!(m:num) (n:num).
    (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
    (int_of_num:num->int)((m:num) MOD (n:num)) [1]
proof
  !(m:num) (n:num).
      (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
      (int_of_num:num->int)((m:num) DIV (n:num)) /\
      (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
      (int_of_num:num->int)((m:num) MOD (n:num)) [2]
  proof
    let m n be num;
    (n:num) = 0
    ==> (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
        (int_of_num:num->int)((m:num) DIV (n:num)) /\
        (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
        (int_of_num:num->int)((m:num) MOD (n:num)) [3]
    proof
      assume (n:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; DIV_ZERO; MOD_ZERO]),4;
    ~((n:num) = 0)
    ==> (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
        (int_of_num:num->int)((m:num) DIV (n:num)) /\
        (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
        (int_of_num:num->int)((m:num) MOD (n:num)) [5]
    proof
      assume ~((n:num) = 0) [6];
      (m:num) = (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) /\
      (m:num) MOD (n:num) < (n:num) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIVISION),6,6;
      (int_of_num:num->int)(m:num) =
      (int_of_num:num->int)((m:num) DIV (n:num) * (n:num) +
                            (m:num) MOD (n:num)) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)((m:num) MOD (n:num))) /\
      (int_lt:int->int->bool)
      ((int_of_num:num->int)((m:num) MOD (n:num)))
      ((int_of_num:num->int)(n:num)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_POS; INT_OF_NUM_EQ; INT_OF_NUM_LT]),6,7;
      (int_of_num:num->int)(m:num) =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       ((int_of_num:num->int)((m:num) DIV (n:num)))
      ((int_of_num:num->int)(n:num)))
      ((int_of_num:num->int)((m:num) MOD (n:num))) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)((m:num) MOD (n:num))) /\
      (int_lt:int->int->bool)
      ((int_of_num:num->int)((m:num) MOD (n:num)))
      ((int_abs:int->int) ((int_of_num:num->int)(n:num))) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_ABS_NUM]),6,8;
      (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
      (int_of_num:num->int)((m:num) DIV (n:num)) /\
      (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
      (int_of_num:num->int)((m:num) MOD (n:num)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; DIV_ZERO; MOD_ZERO]),6,10;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
  (!(m:num) (n:num).
       (int_of_num:num->int)(m:num) div (int_of_num:num->int)(n:num) =
       (int_of_num:num->int)((m:num) DIV (n:num))) /\
  (!(m:num) (n:num).
       (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
       (int_of_num:num->int)((m:num) MOD (n:num))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. &m div &n = &(m DIV n)) /\\\n   (!m n. &m rem &n = &(m MOD n))") (ACCEPT_TAC o CONJUNCT2)),11;
|miz}));;

let INT_DIV_REFL,INT_REM_REFL = ((Miz3_inline.theorem "@binding:int.ml:1495:4:INT_DIV_REFL:0" {miz|!(n:int).
    (n:int) div (n:int) =
    (if (n:int) = (int_of_num:num->int)0
     then (int_of_num:num->int)0
     else (int_of_num:num->int)1) [1]
proof
  !(n:int).
      (n:int) div (n:int) =
      (if (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_of_num:num->int)1) /\
      (n:int) rem (n:int) = (int_of_num:num->int)0 [2]
  proof
    let n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (n:int) div (n:int) = (int_of_num:num->int)0 /\
        (n:int) rem (n:int) = (int_of_num:num->int)0 [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INT_DIV_0; INT_REM_0]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (n:int) div (n:int) = (int_of_num:num->int)1 /\
        (n:int) rem (n:int) = (int_of_num:num->int)0 [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (n:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)1) (n:int))
      ((int_of_num:num->int)0) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) (n:int)) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),6;
      (n:int) div (n:int) = (int_of_num:num->int)1 /\
      (n:int) rem (n:int) = (int_of_num:num->int)0 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),6,8;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  (!(n:int).
       (n:int) div (n:int) =
       (if (n:int) = (int_of_num:num->int)0
        then (int_of_num:num->int)0
        else (int_of_num:num->int)1)) /\
  (!(n:int). (n:int) rem (n:int) = (int_of_num:num->int)0) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n. n div n = if n = &0 then &0 else &1) /\\\n   (!n. n rem n = &0)") (ACCEPT_TAC o CONJUNCT1)),9;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1495:17:INT_REM_REFL:0" {miz|!(n:int). (n:int) rem (n:int) = (int_of_num:num->int)0 [1]
proof
  !(n:int).
      (n:int) div (n:int) =
      (if (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_of_num:num->int)1) /\
      (n:int) rem (n:int) = (int_of_num:num->int)0 [2]
  proof
    let n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (n:int) div (n:int) = (int_of_num:num->int)0 /\
        (n:int) rem (n:int) = (int_of_num:num->int)0 [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INT_DIV_0; INT_REM_0]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (n:int) div (n:int) = (int_of_num:num->int)1 /\
        (n:int) rem (n:int) = (int_of_num:num->int)0 [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (n:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((int_of_num:num->int)1) (n:int))
      ((int_of_num:num->int)0) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) (n:int)) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),6;
      (n:int) div (n:int) = (int_of_num:num->int)1 /\
      (n:int) rem (n:int) = (int_of_num:num->int)0 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),6,8;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  (!(n:int).
       (n:int) div (n:int) =
       (if (n:int) = (int_of_num:num->int)0
        then (int_of_num:num->int)0
        else (int_of_num:num->int)1)) /\
  (!(n:int). (n:int) rem (n:int) = (int_of_num:num->int)0) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n. n div n = if n = &0 then &0 else &1) /\\\n   (!n. n rem n = &0)") (ACCEPT_TAC o CONJUNCT2)),9;
|miz}));;

let INT_DIV_LNEG,INT_REM_LNEG = ((Miz3_inline.theorem "@binding:int.ml:1502:4:INT_DIV_LNEG:0" {miz|!(m:int) (n:int).
    (int_neg:int->int) (m:int) div (n:int) =
    (if (m:int) rem (n:int) = (int_of_num:num->int)0
     then (int_neg:int->int) ((m:int) div (n:int))
     else (int_sub:int->int->int)
          ((int_neg:int->int) ((m:int) div (n:int)))
          ((int_sgn:int->int) (n:int))) [1]
proof
  !(m:int) (n:int).
      (int_neg:int->int) (m:int) div (n:int) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_neg:int->int) ((m:int) div (n:int))
       else (int_sub:int->int->int)
            ((int_neg:int->int) ((m:int) div (n:int)))
            ((int_sgn:int->int) (n:int))) /\
      (int_neg:int->int) (m:int) rem (n:int) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) [2]
  proof
    let m n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (int_neg:int->int) (m:int) div (n:int) =
        (if (m:int) rem (n:int) = (int_of_num:num->int)0
         then (int_neg:int->int) ((m:int) div (n:int))
         else (int_sub:int->int->int)
              ((int_neg:int->int) ((m:int) div (n:int)))
              ((int_sgn:int->int) (n:int))) /\
        (int_neg:int->int) (m:int) rem (n:int) =
        (if (m:int) rem (n:int) = (int_of_num:num->int)0
         then (int_of_num:num->int)0
         else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
              ((m:int) rem (n:int))) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
      (int_of_num:num->int)0 =
      (if (m:int) = (int_of_num:num->int)0
       then (int_neg:int->int) ((int_of_num:num->int)0)
       else (int_sub:int->int->int)
            ((int_neg:int->int) ((int_of_num:num->int)0))
            ((int_of_num:num->int)0)) /\
      (int_neg:int->int) (m:int) =
      (if (m:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int)
            ((int_abs:int->int) ((int_of_num:num->int)0))
            (m:int)) [5] by MIZ3_HOL_CONTEXT [""] (INT_ARITH_TAC),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; INT_SGN_0]),4,5;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_neg:int->int) (m:int) div (n:int) =
        (if (m:int) rem (n:int) = (int_of_num:num->int)0
         then (int_neg:int->int) ((m:int) div (n:int))
         else (int_sub:int->int->int)
              ((int_neg:int->int) ((m:int) div (n:int)))
              ((int_sgn:int->int) (n:int))) /\
        (int_neg:int->int) (m:int) rem (n:int) =
        (if (m:int) rem (n:int) = (int_of_num:num->int)0
         then (int_of_num:num->int)0
         else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
              ((m:int) rem (n:int))) [6]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [7];
      (m:int) rem (n:int) = (int_of_num:num->int)0
      ==> (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
          ((m:int) rem (n:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((m:int) rem (n:int)) /\
          (int_lt:int->int->bool) ((m:int) rem (n:int))
          ((int_abs:int->int) (n:int))
      ==> (int_neg:int->int) (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_neg:int->int) ((m:int) div (n:int)))
          (n:int))
          (if (T:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          (if (T:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_lt:int->int->bool)
          (if (T:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int)))
          ((int_abs:int->int) (n:int)) [8]
      proof
        assume (m:int) rem (n:int) = (int_of_num:num->int)0 [9];
        (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
        ((int_of_num:num->int)0) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_of_num:num->int)0) /\
        (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_abs:int->int) (n:int))
        ==> (int_neg:int->int) (m:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int)
             ((int_neg:int->int) ((m:int) div (n:int)))
            (n:int))
            ((int_of_num:num->int)0) /\
            (int_le:int->int->bool) ((int_of_num:num->int)0)
            ((int_of_num:num->int)0) /\
            (int_lt:int->int->bool) ((int_of_num:num->int)0)
            ((int_abs:int->int) (n:int)) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_INT_ARITH_TAC),7,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INT_SGN_ABS_ALT;
  INT_ARITH
    (parse_term "--m:int = (--x - y) * z + w <=> m = x * z + y * z - w")]),7,9,10;
      ~((m:int) rem (n:int) = (int_of_num:num->int)0)
      ==> (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
          ((m:int) rem (n:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((m:int) rem (n:int)) /\
          (int_lt:int->int->bool) ((m:int) rem (n:int))
          ((int_abs:int->int) (n:int))
      ==> (int_neg:int->int) (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_sub:int->int->int)
            ((int_neg:int->int) ((m:int) div (n:int)))
           ((int_sgn:int->int) (n:int)))
          (n:int))
          (if (F:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          (if (F:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_lt:int->int->bool)
          (if (F:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int)))
          ((int_abs:int->int) (n:int)) [11]
      proof
        assume ~((m:int) rem (n:int) = (int_of_num:num->int)0) [12];
        (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
        ((m:int) rem (n:int)) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((m:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((m:int) rem (n:int))
        ((int_abs:int->int) (n:int))
        ==> (m:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
            ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int)))) /\
            (int_le:int->int->bool) ((int_of_num:num->int)0)
            ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) /\
            (int_lt:int->int->bool)
            ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int)))
            ((int_abs:int->int) (n:int)) [13]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_INT_ARITH_TAC),7,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INT_SGN_ABS_ALT;
  INT_ARITH
    (parse_term "--m:int = (--x - y) * z + w <=> m = x * z + y * z - w")]),7,12,13;
      (m:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
      ((m:int) rem (n:int)) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((m:int) rem (n:int)) /\
      (int_lt:int->int->bool) ((m:int) rem (n:int))
      ((int_abs:int->int) (n:int))
      ==> (int_neg:int->int) (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           (if (m:int) rem (n:int) = (int_of_num:num->int)0
            then (int_neg:int->int) ((m:int) div (n:int))
            else (int_sub:int->int->int)
                 ((int_neg:int->int) ((m:int) div (n:int)))
                 ((int_sgn:int->int) (n:int)))
          (n:int))
          (if (m:int) rem (n:int) = (int_of_num:num->int)0
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          (if (m:int) rem (n:int) = (int_of_num:num->int)0
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_lt:int->int->bool)
          (if (m:int) rem (n:int) = (int_of_num:num->int)0
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int)))
          ((int_abs:int->int) (n:int)) [14]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),7,8,11;
      (int_neg:int->int) (m:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       (if (m:int) rem (n:int) = (int_of_num:num->int)0
        then (int_neg:int->int) ((m:int) div (n:int))
        else (int_sub:int->int->int)
             ((int_neg:int->int) ((m:int) div (n:int)))
             ((int_sgn:int->int) (n:int)))
      (n:int))
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) /\
      (int_lt:int->int->bool)
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int)))
      ((int_abs:int->int) (n:int)) [15]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "m:int"))) (MATCH_MP INT_DIVISION))),7,14;
      (int_neg:int->int) (m:int) div (n:int) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_neg:int->int) ((m:int) div (n:int))
       else (int_sub:int->int->int)
            ((int_neg:int->int) ((m:int) div (n:int)))
            ((int_sgn:int->int) (n:int))) /\
      (int_neg:int->int) (m:int) rem (n:int) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),7,15;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),7,16;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,6;
  (!(m:int) (n:int).
       (int_neg:int->int) (m:int) div (n:int) =
       (if (m:int) rem (n:int) = (int_of_num:num->int)0
        then (int_neg:int->int) ((m:int) div (n:int))
        else (int_sub:int->int->int)
             ((int_neg:int->int) ((m:int) div (n:int)))
             ((int_sgn:int->int) (n:int)))) /\
  (!(m:int) (n:int).
       (int_neg:int->int) (m:int) rem (n:int) =
       (if (m:int) rem (n:int) = (int_of_num:num->int)0
        then (int_of_num:num->int)0
        else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
             ((m:int) rem (n:int)))) [17]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. --m div n =\n          if m rem n = &0 then --(m div n) else --(m div n) - int_sgn n) /\\\n   (!m n. --m rem n =\n          if m rem n = &0 then &0 else abs n - m rem n)") (ACCEPT_TAC o CONJUNCT1)),17;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1502:17:INT_REM_LNEG:0" {miz|!(m:int) (n:int).
    (int_neg:int->int) (m:int) rem (n:int) =
    (if (m:int) rem (n:int) = (int_of_num:num->int)0
     then (int_of_num:num->int)0
     else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
          ((m:int) rem (n:int))) [1]
proof
  !(m:int) (n:int).
      (int_neg:int->int) (m:int) div (n:int) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_neg:int->int) ((m:int) div (n:int))
       else (int_sub:int->int->int)
            ((int_neg:int->int) ((m:int) div (n:int)))
            ((int_sgn:int->int) (n:int))) /\
      (int_neg:int->int) (m:int) rem (n:int) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) [2]
  proof
    let m n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (int_neg:int->int) (m:int) div (n:int) =
        (if (m:int) rem (n:int) = (int_of_num:num->int)0
         then (int_neg:int->int) ((m:int) div (n:int))
         else (int_sub:int->int->int)
              ((int_neg:int->int) ((m:int) div (n:int)))
              ((int_sgn:int->int) (n:int))) /\
        (int_neg:int->int) (m:int) rem (n:int) =
        (if (m:int) rem (n:int) = (int_of_num:num->int)0
         then (int_of_num:num->int)0
         else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
              ((m:int) rem (n:int))) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
      (int_of_num:num->int)0 =
      (if (m:int) = (int_of_num:num->int)0
       then (int_neg:int->int) ((int_of_num:num->int)0)
       else (int_sub:int->int->int)
            ((int_neg:int->int) ((int_of_num:num->int)0))
            ((int_of_num:num->int)0)) /\
      (int_neg:int->int) (m:int) =
      (if (m:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int)
            ((int_abs:int->int) ((int_of_num:num->int)0))
            (m:int)) [5] by MIZ3_HOL_CONTEXT [""] (INT_ARITH_TAC),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_DIV_0; INT_REM_0; INT_SGN_0]),4,5;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (int_neg:int->int) (m:int) div (n:int) =
        (if (m:int) rem (n:int) = (int_of_num:num->int)0
         then (int_neg:int->int) ((m:int) div (n:int))
         else (int_sub:int->int->int)
              ((int_neg:int->int) ((m:int) div (n:int)))
              ((int_sgn:int->int) (n:int))) /\
        (int_neg:int->int) (m:int) rem (n:int) =
        (if (m:int) rem (n:int) = (int_of_num:num->int)0
         then (int_of_num:num->int)0
         else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
              ((m:int) rem (n:int))) [6]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [7];
      (m:int) rem (n:int) = (int_of_num:num->int)0
      ==> (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
          ((m:int) rem (n:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((m:int) rem (n:int)) /\
          (int_lt:int->int->bool) ((m:int) rem (n:int))
          ((int_abs:int->int) (n:int))
      ==> (int_neg:int->int) (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_neg:int->int) ((m:int) div (n:int)))
          (n:int))
          (if (T:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          (if (T:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_lt:int->int->bool)
          (if (T:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int)))
          ((int_abs:int->int) (n:int)) [8]
      proof
        assume (m:int) rem (n:int) = (int_of_num:num->int)0 [9];
        (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
        ((int_of_num:num->int)0) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_of_num:num->int)0) /\
        (int_lt:int->int->bool) ((int_of_num:num->int)0)
        ((int_abs:int->int) (n:int))
        ==> (int_neg:int->int) (m:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int)
             ((int_neg:int->int) ((m:int) div (n:int)))
            (n:int))
            ((int_of_num:num->int)0) /\
            (int_le:int->int->bool) ((int_of_num:num->int)0)
            ((int_of_num:num->int)0) /\
            (int_lt:int->int->bool) ((int_of_num:num->int)0)
            ((int_abs:int->int) (n:int)) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_INT_ARITH_TAC),7,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INT_SGN_ABS_ALT;
  INT_ARITH
    (parse_term "--m:int = (--x - y) * z + w <=> m = x * z + y * z - w")]),7,9,10;
      ~((m:int) rem (n:int) = (int_of_num:num->int)0)
      ==> (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
          ((m:int) rem (n:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((m:int) rem (n:int)) /\
          (int_lt:int->int->bool) ((m:int) rem (n:int))
          ((int_abs:int->int) (n:int))
      ==> (int_neg:int->int) (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_sub:int->int->int)
            ((int_neg:int->int) ((m:int) div (n:int)))
           ((int_sgn:int->int) (n:int)))
          (n:int))
          (if (F:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          (if (F:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_lt:int->int->bool)
          (if (F:bool)
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int)))
          ((int_abs:int->int) (n:int)) [11]
      proof
        assume ~((m:int) rem (n:int) = (int_of_num:num->int)0) [12];
        (m:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
        ((m:int) rem (n:int)) /\
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((m:int) rem (n:int)) /\
        (int_lt:int->int->bool) ((m:int) rem (n:int))
        ((int_abs:int->int) (n:int))
        ==> (m:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
            ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int)))) /\
            (int_le:int->int->bool) ((int_of_num:num->int)0)
            ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) /\
            (int_lt:int->int->bool)
            ((int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int)))
            ((int_abs:int->int) (n:int)) [13]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_INT_ARITH_TAC),7,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INT_SGN_ABS_ALT;
  INT_ARITH
    (parse_term "--m:int = (--x - y) * z + w <=> m = x * z + y * z - w")]),7,12,13;
      (m:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))
      ((m:int) rem (n:int)) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((m:int) rem (n:int)) /\
      (int_lt:int->int->bool) ((m:int) rem (n:int))
      ((int_abs:int->int) (n:int))
      ==> (int_neg:int->int) (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           (if (m:int) rem (n:int) = (int_of_num:num->int)0
            then (int_neg:int->int) ((m:int) div (n:int))
            else (int_sub:int->int->int)
                 ((int_neg:int->int) ((m:int) div (n:int)))
                 ((int_sgn:int->int) (n:int)))
          (n:int))
          (if (m:int) rem (n:int) = (int_of_num:num->int)0
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          (if (m:int) rem (n:int) = (int_of_num:num->int)0
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int))) /\
          (int_lt:int->int->bool)
          (if (m:int) rem (n:int) = (int_of_num:num->int)0
           then (int_of_num:num->int)0
           else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
                ((m:int) rem (n:int)))
          ((int_abs:int->int) (n:int)) [14]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),7,8,11;
      (int_neg:int->int) (m:int) =
      (int_add:int->int->int)
      ((int_mul:int->int->int)
       (if (m:int) rem (n:int) = (int_of_num:num->int)0
        then (int_neg:int->int) ((m:int) div (n:int))
        else (int_sub:int->int->int)
             ((int_neg:int->int) ((m:int) div (n:int)))
             ((int_sgn:int->int) (n:int)))
      (n:int))
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) /\
      (int_lt:int->int->bool)
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int)))
      ((int_abs:int->int) (n:int)) [15]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "m:int"))) (MATCH_MP INT_DIVISION))),7,14;
      (int_neg:int->int) (m:int) div (n:int) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_neg:int->int) ((m:int) div (n:int))
       else (int_sub:int->int->int)
            ((int_neg:int->int) ((m:int) div (n:int)))
            ((int_sgn:int->int) (n:int))) /\
      (int_neg:int->int) (m:int) rem (n:int) =
      (if (m:int) rem (n:int) = (int_of_num:num->int)0
       then (int_of_num:num->int)0
       else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
            ((m:int) rem (n:int))) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),7,15;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),7,16;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,6;
  (!(m:int) (n:int).
       (int_neg:int->int) (m:int) div (n:int) =
       (if (m:int) rem (n:int) = (int_of_num:num->int)0
        then (int_neg:int->int) ((m:int) div (n:int))
        else (int_sub:int->int->int)
             ((int_neg:int->int) ((m:int) div (n:int)))
             ((int_sgn:int->int) (n:int)))) /\
  (!(m:int) (n:int).
       (int_neg:int->int) (m:int) rem (n:int) =
       (if (m:int) rem (n:int) = (int_of_num:num->int)0
        then (int_of_num:num->int)0
        else (int_sub:int->int->int) ((int_abs:int->int) (n:int))
             ((m:int) rem (n:int)))) [17]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. --m div n =\n          if m rem n = &0 then --(m div n) else --(m div n) - int_sgn n) /\\\n   (!m n. --m rem n =\n          if m rem n = &0 then &0 else abs n - m rem n)") (ACCEPT_TAC o CONJUNCT2)),17;
|miz}));;

let INT_DIV_NEG2 = Miz3_inline.prove
 (`!m n. --m div --n = if m rem n = &0 then m div n else m div n + int_sgn n`,
  ("@binding:int.ml:1517:4:INT_DIV_NEG2:0", {miz|!m n. (--m div --n = (if m rem n = &0 then m div n else m div n + int_sgn n)) by (REWRITE_TAC [INT_DIV_RNEG; INT_DIV_LNEG; INT_SGN_NEG; INT_REM_RNEG] THEN INT_ARITH_TAC);
|miz}));;

let INT_REM_NEG2 = Miz3_inline.prove
 (`!m n. --m rem --n = if m rem n = &0 then &0 else abs n - m rem n`,
  ("@binding:int.ml:1522:4:INT_REM_NEG2:0", {miz|forall m n.
    --m rem --n = (if m rem n = &0 then &0 else abs n - m rem n) by (REWRITE_TAC [INT_REM_LNEG; INT_REM_RNEG] THEN INT_ARITH_TAC);
|miz}));;

let INT_DIV_1,INT_REM_1 = ((Miz3_inline.theorem "@binding:int.ml:1526:4:INT_DIV_1:0" {miz|!(n:int). (n:int) div (int_of_num:num->int)1 = (n:int) [1]
proof
  !(n:int).
      (n:int) div (int_of_num:num->int)1 = (n:int) /\
      (n:int) rem (int_of_num:num->int)1 = (int_of_num:num->int)0 [2]
  proof
    let n be int;
    (n:int) =
    (int_add:int->int->int)
    ((int_mul:int->int->int) (n:int) ((int_of_num:num->int)1))
    ((int_of_num:num->int)0) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_of_num:num->int)0) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_abs:int->int) ((int_of_num:num->int)1)) [3] by INT_ARITH_TAC;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),3;
  (!(n:int). (n:int) div (int_of_num:num->int)1 = (n:int)) /\
  (!(n:int).
       (n:int) rem (int_of_num:num->int)1 = (int_of_num:num->int)0) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "(!n. n div &1 = n) /\\\n   (!n. n rem &1 = &0)") (ACCEPT_TAC o CONJUNCT1)),4;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1526:14:INT_REM_1:0" {miz|!(n:int). (n:int) rem (int_of_num:num->int)1 = (int_of_num:num->int)0 [1]
proof
  !(n:int).
      (n:int) div (int_of_num:num->int)1 = (n:int) /\
      (n:int) rem (int_of_num:num->int)1 = (int_of_num:num->int)0 [2]
  proof
    let n be int;
    (n:int) =
    (int_add:int->int->int)
    ((int_mul:int->int->int) (n:int) ((int_of_num:num->int)1))
    ((int_of_num:num->int)0) /\
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_of_num:num->int)0) /\
    (int_lt:int->int->bool) ((int_of_num:num->int)0)
    ((int_abs:int->int) ((int_of_num:num->int)1)) [3] by INT_ARITH_TAC;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),3;
  (!(n:int). (n:int) div (int_of_num:num->int)1 = (n:int)) /\
  (!(n:int).
       (n:int) rem (int_of_num:num->int)1 = (int_of_num:num->int)0) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "(!n. n div &1 = n) /\\\n   (!n. n rem &1 = &0)") (ACCEPT_TAC o CONJUNCT2)),4;
|miz}));;

let INT_DIV_MUL,INT_REM_MUL = ((Miz3_inline.theorem "@binding:int.ml:1532:4:INT_DIV_MUL:0" {miz|(!(m:int) (n:int).
     ~((n:int) = (int_of_num:num->int)0)
     ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) = (m:int)) /\
(!(m:int) (n:int).
     ~((m:int) = (int_of_num:num->int)0)
     ==> (int_mul:int->int->int) (m:int) (n:int) div (m:int) = (n:int)) [1]
proof
  ((!(m:int) (n:int).
        ~((n:int) = (int_of_num:num->int)0)
        ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
            (m:int))
   ==> (!(m:int) (n:int).
            ~((m:int) = (int_of_num:num->int)0)
            ==> (int_mul:int->int->int) (m:int) (n:int) div (m:int) =
                (n:int))) /\
  ((!(m:int) (n:int).
        (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
        (int_of_num:num->int)0)
   ==> (!(m:int) (n:int).
            (int_mul:int->int->int) (m:int) (n:int) rem (m:int) =
            (int_of_num:num->int)0)) [2] by MESON_TAC [INT_MUL_SYM];
  !(m:int) (n:int).
      (~((n:int) = (int_of_num:num->int)0)
       ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
           (m:int)) /\
      (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
      (int_of_num:num->int)0 [3]
  proof
    let m n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (~((n:int) = (int_of_num:num->int)0)
         ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
             (m:int)) /\
        (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
        (int_of_num:num->int)0 [4]
    proof
      assume (n:int) = (int_of_num:num->int)0 [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_REM_0; INT_MUL_RZERO]),5;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (~((n:int) = (int_of_num:num->int)0)
         ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
             (m:int)) /\
        (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
        (int_of_num:num->int)0 [6]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [7];
      (int_mul:int->int->int) (m:int) (n:int) =
      (int_add:int->int->int) ((int_mul:int->int->int) (m:int) (n:int))
      ((int_of_num:num->int)0) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) (n:int)) [8]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),7;
      (int_mul:int->int->int) (m:int) (n:int) div (n:int) = (m:int) /\
      (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
      (int_of_num:num->int)0 [9]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),7,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_REM_0; INT_MUL_RZERO]),7,9;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),4,6;
  (!(m:int) (n:int).
       ~((n:int) = (int_of_num:num->int)0)
       ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
           (m:int)) /\
  (!(m:int) (n:int).
       (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
       (int_of_num:num->int)0) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),3;
  (((!(m:int) (n:int).
         ~((n:int) = (int_of_num:num->int)0)
         ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
             (m:int))
    ==> (!(m:int) (n:int).
             ~((m:int) = (int_of_num:num->int)0)
             ==> (int_mul:int->int->int) (m:int) (n:int) div (m:int) =
                 (n:int))) /\
   ((!(m:int) (n:int).
         (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
         (int_of_num:num->int)0)
    ==> (!(m:int) (n:int).
             (int_mul:int->int->int) (m:int) (n:int) rem (m:int) =
             (int_of_num:num->int)0))) /\
  (!(m:int) (n:int).
       ~((n:int) = (int_of_num:num->int)0)
       ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
           (m:int)) /\
  (!(m:int) (n:int).
       (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
       (int_of_num:num->int)0) [11]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,10;
  ((!(m:int) (n:int).
        ~((n:int) = (int_of_num:num->int)0)
        ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
            (m:int)) /\
   (!(m:int) (n:int).
        ~((m:int) = (int_of_num:num->int)0)
        ==> (int_mul:int->int->int) (m:int) (n:int) div (m:int) =
            (n:int))) /\
  (!(m:int) (n:int).
       (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
       (int_of_num:num->int)0) /\
  (!(m:int) (n:int).
       (int_mul:int->int->int) (m:int) (n:int) rem (m:int) =
       (int_of_num:num->int)0) [12]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "((p ==> p') /\\ (q ==> q')) /\\ p /\\ q ==> (p /\\ p') /\\ (q /\\ q')"))),11;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "((!m n. ~(n = &0) ==> (m * n) div n = m) /\\\n    (!m n. ~(m = &0) ==> (m * n) div m = n)) /\\\n   ((!m n. (m * n) rem n = &0) /\\\n    (!m n. (m * n) rem m = &0))") (ACCEPT_TAC o CONJUNCT1)),12;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1532:16:INT_REM_MUL:0" {miz|(!(m:int) (n:int).
     (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
     (int_of_num:num->int)0) /\
(!(m:int) (n:int).
     (int_mul:int->int->int) (m:int) (n:int) rem (m:int) =
     (int_of_num:num->int)0) [1]
proof
  ((!(m:int) (n:int).
        ~((n:int) = (int_of_num:num->int)0)
        ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
            (m:int))
   ==> (!(m:int) (n:int).
            ~((m:int) = (int_of_num:num->int)0)
            ==> (int_mul:int->int->int) (m:int) (n:int) div (m:int) =
                (n:int))) /\
  ((!(m:int) (n:int).
        (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
        (int_of_num:num->int)0)
   ==> (!(m:int) (n:int).
            (int_mul:int->int->int) (m:int) (n:int) rem (m:int) =
            (int_of_num:num->int)0)) [2] by MESON_TAC [INT_MUL_SYM];
  !(m:int) (n:int).
      (~((n:int) = (int_of_num:num->int)0)
       ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
           (m:int)) /\
      (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
      (int_of_num:num->int)0 [3]
  proof
    let m n be int;
    (n:int) = (int_of_num:num->int)0
    ==> (~((n:int) = (int_of_num:num->int)0)
         ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
             (m:int)) /\
        (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
        (int_of_num:num->int)0 [4]
    proof
      assume (n:int) = (int_of_num:num->int)0 [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_REM_0; INT_MUL_RZERO]),5;
    ~((n:int) = (int_of_num:num->int)0)
    ==> (~((n:int) = (int_of_num:num->int)0)
         ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
             (m:int)) /\
        (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
        (int_of_num:num->int)0 [6]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [7];
      (int_mul:int->int->int) (m:int) (n:int) =
      (int_add:int->int->int) ((int_mul:int->int->int) (m:int) (n:int))
      ((int_of_num:num->int)0) /\
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0) /\
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_abs:int->int) (n:int)) [8]
        by MIZ3_HOL_CONTEXT [""] (ASM_INT_ARITH_TAC),7;
      (int_mul:int->int->int) (m:int) (n:int) div (n:int) = (m:int) /\
      (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
      (int_of_num:num->int)0 [9]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),7,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_REM_0; INT_MUL_RZERO]),7,9;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),4,6;
  (!(m:int) (n:int).
       ~((n:int) = (int_of_num:num->int)0)
       ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
           (m:int)) /\
  (!(m:int) (n:int).
       (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
       (int_of_num:num->int)0) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),3;
  (((!(m:int) (n:int).
         ~((n:int) = (int_of_num:num->int)0)
         ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
             (m:int))
    ==> (!(m:int) (n:int).
             ~((m:int) = (int_of_num:num->int)0)
             ==> (int_mul:int->int->int) (m:int) (n:int) div (m:int) =
                 (n:int))) /\
   ((!(m:int) (n:int).
         (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
         (int_of_num:num->int)0)
    ==> (!(m:int) (n:int).
             (int_mul:int->int->int) (m:int) (n:int) rem (m:int) =
             (int_of_num:num->int)0))) /\
  (!(m:int) (n:int).
       ~((n:int) = (int_of_num:num->int)0)
       ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
           (m:int)) /\
  (!(m:int) (n:int).
       (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
       (int_of_num:num->int)0) [11]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,10;
  ((!(m:int) (n:int).
        ~((n:int) = (int_of_num:num->int)0)
        ==> (int_mul:int->int->int) (m:int) (n:int) div (n:int) =
            (m:int)) /\
   (!(m:int) (n:int).
        ~((m:int) = (int_of_num:num->int)0)
        ==> (int_mul:int->int->int) (m:int) (n:int) div (m:int) =
            (n:int))) /\
  (!(m:int) (n:int).
       (int_mul:int->int->int) (m:int) (n:int) rem (n:int) =
       (int_of_num:num->int)0) /\
  (!(m:int) (n:int).
       (int_mul:int->int->int) (m:int) (n:int) rem (m:int) =
       (int_of_num:num->int)0) [12]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "((p ==> p') /\\ (q ==> q')) /\\ p /\\ q ==> (p /\\ p') /\\ (q /\\ q')"))),11;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "((!m n. ~(n = &0) ==> (m * n) div n = m) /\\\n    (!m n. ~(m = &0) ==> (m * n) div m = n)) /\\\n   ((!m n. (m * n) rem n = &0) /\\\n    (!m n. (m * n) rem m = &0))") (ACCEPT_TAC o CONJUNCT2)),12;
|miz}));;

let INT_DIV_LT_EQ = Miz3_inline.prove
 (`!a b c. &0 < a ==> (b div a < c <=> b < a * c)`,
  ("@binding:int.ml:1544:4:INT_DIV_LT_EQ:0", {miz|!(a:int) (b:int) (c:int).
    (int_lt:int->int->bool) ((int_of_num:num->int)0) (a:int)
    ==> (int_lt:int->int->bool) ((b:int) div (a:int)) (c:int) =
        (int_lt:int->int->bool) (b:int)
        ((int_mul:int->int->int) (a:int) (c:int)) [1]
proof
  !(n:num) (b:int) (c:int).
      (int_lt:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)(n:num))
      ==> (int_lt:int->int->bool)
          ((b:int) div (int_of_num:num->int)(n:num))
          (c:int) =
          (int_lt:int->int->bool) (b:int)
          ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
          (c:int)) [2]
  proof
    let n be num;
    0 < (n:num)
    ==> (!(b:int) (c:int).
             (int_lt:int->int->bool)
             ((b:int) div (int_of_num:num->int)(n:num))
             (c:int) =
             (int_lt:int->int->bool) (b:int)
             ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
             (c:int))) [3]
    proof
      assume 0 < (n:num) [4];
      !(n':num) (n'':num).
          ((n':num) DIV (n:num) < (n'':num)) =
          ((n':num) < (n:num) * (n'':num)) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [RDIV_LT_EQ; LE_1]),4;
      !(n':num).
          (!(n'':num).
               (int_lt:int->int->bool)
               ((int_of_num:num->int)((n':num) DIV (n:num)))
               ((int_of_num:num->int)(n'':num)) =
               (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
               ((int_of_num:num->int)((n:num) * (n'':num)))) /\
          (!(n'':num).
               (int_lt:int->int->bool)
               ((int_of_num:num->int)((n':num) DIV (n:num)))
               ((int_neg:int->int) ((int_of_num:num->int)(n'':num))) =
               (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
               ((int_neg:int->int)
               ((int_of_num:num->int)((n:num) * (n'':num))))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_OF_NUM_LT; INT_ARITH (parse_term "~(&m:int < -- &n)")]),4,5;
      !(n':num).
          (!(n'':num).
               (int_lt:int->int->bool)
               ((int_of_num:num->int)((n':num) DIV (n:num)))
               ((int_of_num:num->int)(n'':num)) =
               (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
               ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
               ((int_of_num:num->int)(n'':num)))) /\
          (!(n'':num).
               (int_lt:int->int->bool)
               ((int_of_num:num->int)((n':num) DIV (n:num)))
               ((int_neg:int->int) ((int_of_num:num->int)(n'':num))) =
               (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
               ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
               ((int_neg:int->int) ((int_of_num:num->int)(n'':num))))) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_MUL_RNEG; INT_OF_NUM_MUL]),4,6;
      !(n':num) (c:int).
          (int_lt:int->int->bool)
          ((int_of_num:num->int)(n':num) div
           (int_of_num:num->int)(n:num))
          (c:int) =
          (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
          ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
          (c:int)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_OF_NUM_DIV; FORALL_INT_CASES]),4,7;
      (!(n':num) (c:int).
           (int_lt:int->int->bool)
           ((int_of_num:num->int)(n':num) div
            (int_of_num:num->int)(n:num))
           (c:int) =
           (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
           ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
           (c:int)))
      ==> (!(n':num) (c:int).
               (int_lt:int->int->bool)
               ((int_neg:int->int) ((int_of_num:num->int)(n':num)) div
                (int_of_num:num->int)(n:num))
               (c:int) =
               (int_lt:int->int->bool)
               ((int_neg:int->int) ((int_of_num:num->int)(n':num)))
               ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
               (c:int))) [9]
      proof
        assume !(n':num) (c:int).
                   (int_lt:int->int->bool)
                   ((int_of_num:num->int)(n':num) div
                    (int_of_num:num->int)(n:num))
                   (c:int) =
                   (int_lt:int->int->bool)
                   ((int_of_num:num->int)(n':num))
                   ((int_mul:int->int->int)
                    ((int_of_num:num->int)(n:num))
                   (c:int)) [10];
        !(m:num) (c:int).
            (int_lt:int->int->bool)
            ((int_neg:int->int) ((int_of_num:num->int)(m:num)) div
             (int_of_num:num->int)(n:num))
            (c:int) =
            (int_lt:int->int->bool)
            ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
            ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
            (c:int)) [11]
        proof
          let m be num;
          (int_of_num:num->int)(m:num) rem (int_of_num:num->int)(n:num) =
          (int_of_num:num->int)0
          ==> (!(c:int).
                   (int_lt:int->int->bool)
                   ((int_neg:int->int)
                   ((int_of_num:num->int)(m:num) div
                    (int_of_num:num->int)(n:num)))
                   (c:int) =
                   (int_lt:int->int->bool)
                   ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
                   ((int_mul:int->int->int)
                    ((int_of_num:num->int)(n:num))
                   (c:int))) [12]
          proof
            assume (int_of_num:num->int)(m:num) rem
                   (int_of_num:num->int)(n:num) =
                   (int_of_num:num->int)0 [13];
            !(r:int) (q:int).
                (int_of_num:num->int)(m:num) rem
                (int_of_num:num->int)(n:num) =
                (r:int)
                ==> (int_of_num:num->int)(m:num) div
                    (int_of_num:num->int)(n:num) =
                    (q:int)
                ==> (r:int) = (int_of_num:num->int)0
                ==> (~((int_of_num:num->int)(n:num) =
                       (int_of_num:num->int)0)
                     ==> (int_of_num:num->int)(m:num) =
                         (int_add:int->int->int)
                         ((int_mul:int->int->int) (q:int)
                         ((int_of_num:num->int)(n:num)))
                         (r:int) /\
                         (int_le:int->int->bool)
                         ((int_of_num:num->int)0)
                         (r:int) /\
                         (int_lt:int->int->bool) (r:int)
                         ((int_abs:int->int)
                         ((int_of_num:num->int)(n:num))))
                ==> (!(c:int).
                         (int_lt:int->int->bool)
                         ((int_neg:int->int) (q:int))
                         (c:int) =
                         (int_lt:int->int->bool)
                         ((int_neg:int->int)
                         ((int_of_num:num->int)(m:num)))
                         ((int_mul:int->int->int)
                          ((int_of_num:num->int)(n:num))
                         (c:int))) [14]
            proof
              let r q be int;
              assume (int_of_num:num->int)(m:num) rem
                     (int_of_num:num->int)(n:num) =
                     (r:int) [15];
              assume (int_of_num:num->int)(m:num) div
                     (int_of_num:num->int)(n:num) =
                     (q:int) [16];
              assume (r:int) = (int_of_num:num->int)0 [17];
              (int_of_num:num->int)(m:num) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) (q:int)
              ((int_of_num:num->int)(n:num)))
              ((int_of_num:num->int)0) /\
              (int_le:int->int->bool) ((int_of_num:num->int)0)
              ((int_of_num:num->int)0) /\
              (int_lt:int->int->bool) ((int_of_num:num->int)0)
              ((int_abs:int->int) ((int_of_num:num->int)(n:num)))
              ==> (!(c:int).
                       (int_lt:int->int->bool)
                       ((int_neg:int->int) (q:int))
                       (c:int) =
                       (int_lt:int->int->bool)
                       ((int_neg:int->int)
                       ((int_add:int->int->int)
                        ((int_mul:int->int->int) (q:int)
                        ((int_of_num:num->int)(n:num)))
                       ((int_of_num:num->int)0)))
                       ((int_mul:int->int->int)
                        ((int_of_num:num->int)(n:num))
                       (c:int))) [18]
              proof
                assume (int_of_num:num->int)(m:num) =
                       (int_add:int->int->int)
                       ((int_mul:int->int->int) (q:int)
                       ((int_of_num:num->int)(n:num)))
                       ((int_of_num:num->int)0) /\
                       (int_le:int->int->bool) ((int_of_num:num->int)0)
                       ((int_of_num:num->int)0) /\
                       (int_lt:int->int->bool) ((int_of_num:num->int)0)
                       ((int_abs:int->int)
                       ((int_of_num:num->int)(n:num))) [19];
                !(c:int).
                    (int_lt:int->int->bool)
                    ((int_neg:int->int) (q:int))
                    (c:int) =
                    (int_lt:int->int->bool)
                    ((int_mul:int->int->int)
                     ((int_of_num:num->int)(n:num))
                    ((int_neg:int->int) (q:int)))
                    ((int_mul:int->int->int)
                     ((int_of_num:num->int)(n:num))
                    (c:int)) [20]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [INT_LT_LMUL_EQ; INT_OF_NUM_LT]),4,10,17,16,15,19;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_ARITH (parse_term "--(q * &n + &0:int) = &n * --q")]),4,10,17,16,15,19,20;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INT_OF_NUM_EQ; LE_1]),4,10,17,16,15,18;
            (~((int_of_num:num->int)(n:num) = (int_of_num:num->int)0)
             ==> (int_of_num:num->int)(m:num) =
                 (int_add:int->int->int)
                 ((int_mul:int->int->int)
                  ((int_of_num:num->int)(m:num) div
                   (int_of_num:num->int)(n:num))
                 ((int_of_num:num->int)(n:num)))
                 ((int_of_num:num->int)(m:num) rem
                  (int_of_num:num->int)(n:num)) /\
                 (int_le:int->int->bool) ((int_of_num:num->int)0)
                 ((int_of_num:num->int)(m:num) rem
                  (int_of_num:num->int)(n:num)) /\
                 (int_lt:int->int->bool)
                 ((int_of_num:num->int)(m:num) rem
                  (int_of_num:num->int)(n:num))
                 ((int_abs:int->int) ((int_of_num:num->int)(n:num))))
            ==> (!(c:int).
                     (int_lt:int->int->bool)
                     ((int_neg:int->int)
                     ((int_of_num:num->int)(m:num) div
                      (int_of_num:num->int)(n:num)))
                     (c:int) =
                     (int_lt:int->int->bool)
                     ((int_neg:int->int)
                     ((int_of_num:num->int)(m:num)))
                     ((int_mul:int->int->int)
                      ((int_of_num:num->int)(n:num))
                     (c:int))) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY ABBREV_TAC [parse_term "q = &m div &n"; parse_term "r = &m rem &n"]),4,10,13,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "&m:int"; parse_term "&n:int"] INT_DIVISION)),4,10,13,21;
          ~((int_of_num:num->int)(m:num) rem
            (int_of_num:num->int)(n:num) =
            (int_of_num:num->int)0)
          ==> (!(c:int).
                   (int_lt:int->int->bool)
                   ((int_sub:int->int->int)
                    ((int_neg:int->int)
                    ((int_of_num:num->int)(m:num) div
                     (int_of_num:num->int)(n:num)))
                   ((int_sgn:int->int) ((int_of_num:num->int)(n:num))))
                   (c:int) =
                   (int_lt:int->int->bool)
                   ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
                   ((int_mul:int->int->int)
                    ((int_of_num:num->int)(n:num))
                   (c:int))) [22]
          proof
            assume ~((int_of_num:num->int)(m:num) rem
                     (int_of_num:num->int)(n:num) =
                     (int_of_num:num->int)0) [23];
            !(c:int).
                ~((int_of_num:num->int)(m:num) =
                  (int_mul:int->int->int)
                  ((int_of_num:num->int)(n:num))
                  ((int_neg:int->int) (c:int))) [24]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [INT_REM_MUL]),4,10,23;
            !(c:int).
                ~(int_lt:int->int->bool) ((int_of_num:num->int)(m:num))
                 ((int_mul:int->int->int)
                  ((int_of_num:num->int)(n:num))
                 ((int_neg:int->int) (c:int))) =
                (int_lt:int->int->bool)
                ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
                ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
                (c:int)) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [INT_ARITH
     (parse_term "(~(m:int < n * --c) <=> --m < n * c) <=> ~(m = n * --c)")]),4,10,23,24;
            !(c:int).
                (int_le:int->int->bool)
                ((int_neg:int->int)
                ((int_of_num:num->int)(m:num) div
                 (int_of_num:num->int)(n:num)))
                (c:int) =
                (int_lt:int->int->bool)
                ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
                ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
                (c:int)) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_ARITH (parse_term "--a:int <= b <=> ~(a < --b)")]),4,10,23,25;
            !(c:int).
                (int_lt:int->int->bool)
                ((int_sub:int->int->int)
                 ((int_neg:int->int)
                 ((int_of_num:num->int)(m:num) div
                  (int_of_num:num->int)(n:num)))
                ((int_of_num:num->int)1))
                (c:int) =
                (int_lt:int->int->bool)
                ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
                ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
                (c:int)) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_LT_SUB_RADD; GSYM INT_LE_DISCRETE]),4,10,23,26;
            !(c:int).
                (int_lt:int->int->bool)
                ((int_sub:int->int->int)
                 ((int_neg:int->int)
                 ((int_of_num:num->int)(m:num) div
                  (int_of_num:num->int)(n:num)))
                ((int_sgn:int->int) ((int_of_num:num->int)(n:num))))
                (c:int) =
                (int_lt:int->int->bool)
                ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
                ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
                (c:int)) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INT_SGN; INT_OF_NUM_LT; LE_1]),4,10,23,27;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,10,23,28;
          !(c:int).
              (int_lt:int->int->bool)
              (if (int_of_num:num->int)(m:num) rem
                  (int_of_num:num->int)(n:num) =
                  (int_of_num:num->int)0
               then (int_neg:int->int)
                    ((int_of_num:num->int)(m:num) div
                     (int_of_num:num->int)(n:num))
               else (int_sub:int->int->int)
                    ((int_neg:int->int)
                    ((int_of_num:num->int)(m:num) div
                     (int_of_num:num->int)(n:num)))
                    ((int_sgn:int->int) ((int_of_num:num->int)(n:num))))
              (c:int) =
              (int_lt:int->int->bool)
              ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
              ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
              (c:int)) [29]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,10,12,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INT_DIV_LNEG]),4,10,29;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "m:num")),4,10,11;
      (!(n':num) (c:int).
           (int_lt:int->int->bool)
           ((int_of_num:num->int)(n':num) div
            (int_of_num:num->int)(n:num))
           (c:int) =
           (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
           ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
           (c:int))) /\
      ((!(n':num) (c:int).
            (int_lt:int->int->bool)
            ((int_of_num:num->int)(n':num) div
             (int_of_num:num->int)(n:num))
            (c:int) =
            (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
            ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
            (c:int)))
       ==> (!(n':num) (c:int).
                (int_lt:int->int->bool)
                ((int_neg:int->int) ((int_of_num:num->int)(n':num)) div
                 (int_of_num:num->int)(n:num))
                (c:int) =
                (int_lt:int->int->bool)
                ((int_neg:int->int) ((int_of_num:num->int)(n':num)))
                ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
                (c:int)))) [30]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,8,9;
      (!(n':num) (c:int).
           (int_lt:int->int->bool)
           ((int_of_num:num->int)(n':num) div
            (int_of_num:num->int)(n:num))
           (c:int) =
           (int_lt:int->int->bool) ((int_of_num:num->int)(n':num))
           ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
           (c:int))) /\
      (!(n':num) (c:int).
           (int_lt:int->int->bool)
           ((int_neg:int->int) ((int_of_num:num->int)(n':num)) div
            (int_of_num:num->int)(n:num))
           (c:int) =
           (int_lt:int->int->bool)
           ((int_neg:int->int) ((int_of_num:num->int)(n':num)))
           ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
           (c:int))) [31]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ (p ==> q) ==> p /\\ q"))),4,30;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC I [FORALL_INT_CASES]),4,31;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM; INT_OF_NUM_LT]),3;
  (!(n:num) (b:int) (c:int).
       (int_lt:int->int->bool) ((int_of_num:num->int)0)
       ((int_of_num:num->int)(n:num))
       ==> (int_lt:int->int->bool)
           ((b:int) div (int_of_num:num->int)(n:num))
           (c:int) =
           (int_lt:int->int->bool) (b:int)
           ((int_mul:int->int->int) ((int_of_num:num->int)(n:num))
           (c:int))) /\
  (!(n:num) (b:int) (c:int).
       (int_lt:int->int->bool) ((int_of_num:num->int)0)
       ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
       ==> (int_lt:int->int->bool)
           ((b:int) div
            (int_neg:int->int) ((int_of_num:num->int)(n:num)))
           (c:int) =
           (int_lt:int->int->bool) (b:int)
           ((int_mul:int->int->int)
            ((int_neg:int->int) ((int_of_num:num->int)(n:num)))
           (c:int))) [32]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_ARITH (parse_term "~(&0:int < -- &n)")]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [FORALL_INT_CASES]),32;
|miz}));;

let INT_LE_DIV_EQ = Miz3_inline.prove
 (`!a b c. &0 < a ==> (c <= b div a <=> a * c <= b)`,
  ("@binding:int.ml:1571:4:INT_LE_DIV_EQ:0", {miz|forall a b c. &0 < a ==> (c <= b div a <=> a * c <= b) by SIMP_TAC [GSYM INT_NOT_LT; INT_DIV_LT_EQ];
|miz}));;

let INT_DIV_LE_EQ = Miz3_inline.prove
 (`!a b c. &0 < a ==> (b div a <= c <=> b < a * (c + &1))`,
  ("@binding:int.ml:1575:4:INT_DIV_LE_EQ:0", {miz|forall a b c. &0 < a ==> (b div a <= c <=> b < a * (c + &1)) by SIMP_TAC [INT_LE_DISCRETE; INT_DIV_LT_EQ];
|miz}));;

let INT_LT_DIV_EQ = Miz3_inline.prove
 (`!a b c. &0 < a ==> (c < b div a <=> a * (c + &1) <= b)`,
  ("@binding:int.ml:1579:4:INT_LT_DIV_EQ:0", {miz|forall a b c. &0 < a ==> (c < b div a <=> a * (c + &1) <= b) by SIMP_TAC [GSYM INT_NOT_LE; INT_DIV_LE_EQ];
|miz}));;

let INT_DIV_LE = Miz3_inline.prove
 (`!m n. abs(m div n) <= abs m`,
  ("@binding:int.ml:1583:4:INT_DIV_LE:0", {miz|forall m n. abs (m div n) <= abs m
proof
  forall m.
      (forall n. abs (m div &n) <= abs m) /\
      (forall n. abs (m div -- &n) <= abs m) [sufficient]
  proof
    forall m n. abs (m div &n) <= abs m [sufficient2]
    proof
      forall n m. abs (m div &n) <= abs m [sufficient3]
      proof
        let n be num;
        cases;
        suppose n = 0 [case_hyp];
        qed by ASM_REWRITE_TAC [INT_DIV_0; INT_ABS_NUM; INT_ABS_POS], case_hyp;
        suppose ~(n = 0) [case_hyp2];
          forall m. --abs m <= m div &n /\ m div &n <= abs m [sufficient4]
          proof
            forall m. &n * --abs m <= m /\ m < &n * (abs m + (&1 :int)) [sufficient5]
            proof
              let m be int;
              (&1 :int) <= &n [sufficient9] by ASM_SIMP_TAC [INT_OF_NUM_LE; LE_1], case_hyp2;
              &0 <= abs m /\ (&1 :int) <= &n [sufficient8] by REWRITE_TAC [INT_ABS_POS], sufficient9;
              abs m * &1 <= abs m * &n [sufficient7] by MATCH_MP_TAC INT_LE_LMUL, sufficient8;
              (&0 :int) < &n /\ abs m * &1 <= abs m * &n [sufficient6] by ASM_SIMP_TAC [INT_OF_NUM_LT; LE_1], case_hyp2, sufficient7;
            qed by MATCH_MP_TAC
              (INT_ARITH
                 `&0:int < n /\ abs m * &1 <= abs m * n
                ==> n * --abs m <= m /\ m < n * (abs m + &1)`), sufficient6;
          qed by ASM_SIMP_TAC [INT_LE_DIV_EQ; INT_DIV_LE_EQ; INT_OF_NUM_LT; LE_1], case_hyp2, sufficient5;
        qed by REWRITE_TAC
          [INT_ARITH `abs(x:int) <= a <=> --a <= x /\ x <= a`], sufficient4;
      end;
    qed by GEN_REWRITE_TAC I [SWAP_FORALL_THM], sufficient3;
  qed by REWRITE_TAC [INT_DIV_RNEG; INT_ABS_NEG], sufficient2;
qed by GEN_REWRITE_TAC BINDER_CONV [FORALL_INT_CASES], sufficient;
|miz}));;

let INT_DIV_DIV,INT_REM_MUL_REM = ((Miz3_inline.theorem "@binding:int.ml:1599:4:INT_DIV_DIV:0" {miz|!(m:int) (n:int) (p:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
    ==> (m:int) div (n:int) div (p:int) =
        (m:int) div (int_mul:int->int->int) (n:int) (p:int) [1]
proof
  !(p:int) (m:int) (n:int).
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) div (n:int) div (p:int) =
           (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
           ((m:int) rem (n:int))) [2]
  proof
    let p m n be int;
    (n:int) = (int_of_num:num->int)0
    ==> ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
         ==> (m:int) div (n:int) div (p:int) =
             (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
        ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
         ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (n:int)
             (((m:int) div (n:int)) rem (p:int)))
             ((m:int) rem (n:int))) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [INT_MUL_LZERO; INT_DIV_0; INT_REM_0; INT_DIV_ZERO; INT_ADD_LID; INT_LE_LT]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
         ==> (m:int) div (n:int) div (p:int) =
             (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
        ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
         ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (n:int)
             (((m:int) div (n:int)) rem (p:int)))
             ((m:int) rem (n:int))) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
      ==> ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
           ==> (m:int) div (n:int) div (p:int) =
               (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
          ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
           ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) (n:int)
               (((m:int) div (n:int)) rem (p:int)))
               ((m:int) rem (n:int))) [7]
      proof
        assume (int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int) [8];
        (p:int) = (int_of_num:num->int)0
        ==> (m:int) div (n:int) div (p:int) =
            (m:int) div (int_mul:int->int->int) (n:int) (p:int) /\
            (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) (n:int)
            (((m:int) div (n:int)) rem (p:int)))
            ((m:int) rem (n:int)) [9]
        proof
          assume (p:int) = (int_of_num:num->int)0 [10];
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int) ((m:int) div (n:int)))
          ((int_sub:int->int->int) (m:int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),6,8,10;
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int) ((m:int) div (n:int)))
          ((m:int) rem (n:int)) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_REM_DIV]),6,8,10,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_MUL_RZERO; INT_DIV_0; INT_REM_0]),6,8,10,12;
        ~((p:int) = (int_of_num:num->int)0)
        ==> (m:int) div (n:int) div (p:int) =
            (m:int) div (int_mul:int->int->int) (n:int) (p:int) /\
            (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) (n:int)
            (((m:int) div (n:int)) rem (p:int)))
            ((m:int) rem (n:int)) [13]
        proof
          assume ~((p:int) = (int_of_num:num->int)0) [14];
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int) div (p:int))
          ((int_mul:int->int->int) (n:int) (p:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((m:int) div (n:int))
           ((int_mul:int->int->int) ((m:int) div (n:int) div (p:int))
           (p:int))))
          ((int_sub:int->int->int) (m:int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int)))) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),6,8,14;
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int) div (p:int))
          ((int_mul:int->int->int) (n:int) (p:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int))) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_REM_DIV]),6,8,14,15;
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int))) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [INT_LE_ADD; INT_LE_MUL; INT_LT_IMP_LE; INT_DIVISION]),6,8,14;
          (int_lt:int->int->bool) (((m:int) div (n:int)) rem (p:int))
          ((int_abs:int->int) (p:int)) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [INT_DIVISION]),6,8,14;
          (int_le:int->int->bool)
          ((int_mul:int->int->int) (n:int)
          (((m:int) div (n:int)) rem (p:int)))
          ((int_mul:int->int->int) (n:int)
          ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
          ((int_of_num:num->int)1))) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INT_LE_LMUL_EQ; INT_LE_SUB_LADD; GSYM INT_LT_DISCRETE]),6,8,14,18;
          (int_le:int->int->bool)
          ((int_mul:int->int->int) (n:int)
          (((m:int) div (n:int)) rem (p:int)))
          ((int_mul:int->int->int) (n:int)
          ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
          ((int_of_num:num->int)1))) /\
          (int_lt:int->int->bool) ((m:int) rem (n:int)) (n:int) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INT_LT_REM]),6,8,14,19;
          (int_lt:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
           ((int_of_num:num->int)1)))
          (n:int)) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_LET_ADD2),6,8,14,20;
          (int_le:int->int->bool) (n:int) ((int_abs:int->int) (n:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_abs:int->int) (p:int)) [22]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),6,8,14;
          (int_le:int->int->bool)
          ((int_mul:int->int->int) (n:int)
          ((int_abs:int->int) (p:int)))
          ((int_mul:int->int->int) ((int_abs:int->int) (n:int))
          ((int_abs:int->int) (p:int))) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_LE_RMUL),6,8,14,22;
          (int_le:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
           ((int_of_num:num->int)1)))
          (n:int))
          ((int_abs:int->int)
          ((int_mul:int->int->int) (n:int) (p:int))) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [INT_ARITH (parse_term "n * (p - &1) + n:int = n * p"); INT_ABS_MUL]),6,8,14,23;
          (int_lt:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
           ((int_of_num:num->int)1)))
          (n:int)) /\
          (int_le:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
           ((int_of_num:num->int)1)))
          (n:int))
          ((int_abs:int->int)
          ((int_mul:int->int->int) (n:int) (p:int))) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),6,8,14,21,24;
          (int_lt:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)))
          ((int_abs:int->int)
          ((int_mul:int->int->int) (n:int) (p:int))) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC INT_LTE_TRANS (parse_term "n * (abs p - &1) + n:int")),6,8,14,25;
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int) div (p:int))
          ((int_mul:int->int->int) (n:int) (p:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int))) /\
          (int_lt:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)))
          ((int_abs:int->int)
          ((int_mul:int->int->int) (n:int) (p:int))) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT CONJ_TAC),6,8,14,16,17,26;
          (m:int) div (int_mul:int->int->int) (n:int) (p:int) =
          (m:int) div (n:int) div (p:int) /\
          (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int)
          (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,8,14,27;
          (m:int) div (n:int) div (p:int) =
          (m:int) div (int_mul:int->int->int) (n:int) (p:int) /\
          (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int)
          (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ]),6,8,14,28;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_MUL_RZERO; INT_DIV_0; INT_REM_0]),6,8,14,29;
        (m:int) div (n:int) div (p:int) =
        (m:int) div (int_mul:int->int->int) (n:int) (p:int) /\
        (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) (n:int)
        (((m:int) div (n:int)) rem (p:int)))
        ((m:int) rem (n:int)) [30]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "p:int = &0")),6,8,9,13;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,8,30;
      ~(int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
      ==> ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
           ==> (m:int) div (n:int) div (p:int) =
               (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
          ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
           ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) (n:int)
               (((m:int) div (n:int)) rem (p:int)))
               ((m:int) rem (n:int))) [31]
      proof
        assume ~(int_lt:int->int->bool) ((int_of_num:num->int)0)
                (n:int) [32];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),6,32;
      ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) div (n:int) div (p:int) =
           (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
      ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
           ((m:int) rem (n:int))) [33]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "&0:int < n")),6,7,31;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INT_MUL_LZERO; INT_DIV_0; INT_REM_0; INT_DIV_ZERO; INT_ADD_LID; INT_LE_LT]),6,33;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
  !(m:int) (n:int) (p:int).
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) div (n:int) div (p:int) =
           (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
           ((m:int) rem (n:int))) [34]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (!(m:int) (n:int) (p:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) div (n:int) div (p:int) =
           (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
  (!(m:int) (n:int) (p:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
           ((m:int) rem (n:int))) [35]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),34;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n p. &0 <= n ==> (m div n) div p = m div (n * p)) /\\\n   (!m n p. &0 <= n ==> m rem (n * p) = n * (m div n) rem p + m rem n)") (ACCEPT_TAC o CONJUNCT1)),35;
|miz}),(Miz3_inline.theorem "@binding:int.ml:1599:16:INT_REM_MUL_REM:0" {miz|!(m:int) (n:int) (p:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
    ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) (n:int)
        (((m:int) div (n:int)) rem (p:int)))
        ((m:int) rem (n:int)) [1]
proof
  !(p:int) (m:int) (n:int).
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) div (n:int) div (p:int) =
           (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
           ((m:int) rem (n:int))) [2]
  proof
    let p m n be int;
    (n:int) = (int_of_num:num->int)0
    ==> ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
         ==> (m:int) div (n:int) div (p:int) =
             (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
        ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
         ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (n:int)
             (((m:int) div (n:int)) rem (p:int)))
             ((m:int) rem (n:int))) [3]
    proof
      assume (n:int) = (int_of_num:num->int)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [INT_MUL_LZERO; INT_DIV_0; INT_REM_0; INT_DIV_ZERO; INT_ADD_LID; INT_LE_LT]),4;
    ~((n:int) = (int_of_num:num->int)0)
    ==> ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
         ==> (m:int) div (n:int) div (p:int) =
             (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
        ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
         ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (n:int)
             (((m:int) div (n:int)) rem (p:int)))
             ((m:int) rem (n:int))) [5]
    proof
      assume ~((n:int) = (int_of_num:num->int)0) [6];
      (int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
      ==> ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
           ==> (m:int) div (n:int) div (p:int) =
               (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
          ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
           ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) (n:int)
               (((m:int) div (n:int)) rem (p:int)))
               ((m:int) rem (n:int))) [7]
      proof
        assume (int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int) [8];
        (p:int) = (int_of_num:num->int)0
        ==> (m:int) div (n:int) div (p:int) =
            (m:int) div (int_mul:int->int->int) (n:int) (p:int) /\
            (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) (n:int)
            (((m:int) div (n:int)) rem (p:int)))
            ((m:int) rem (n:int)) [9]
        proof
          assume (p:int) = (int_of_num:num->int)0 [10];
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int) ((m:int) div (n:int)))
          ((int_sub:int->int->int) (m:int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int))) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),6,8,10;
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int) ((m:int) div (n:int)))
          ((m:int) rem (n:int)) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_REM_DIV]),6,8,10,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_MUL_RZERO; INT_DIV_0; INT_REM_0]),6,8,10,12;
        ~((p:int) = (int_of_num:num->int)0)
        ==> (m:int) div (n:int) div (p:int) =
            (m:int) div (int_mul:int->int->int) (n:int) (p:int) /\
            (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
            (int_add:int->int->int)
            ((int_mul:int->int->int) (n:int)
            (((m:int) div (n:int)) rem (p:int)))
            ((m:int) rem (n:int)) [13]
        proof
          assume ~((p:int) = (int_of_num:num->int)0) [14];
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int) div (p:int))
          ((int_mul:int->int->int) (n:int) (p:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((m:int) div (n:int))
           ((int_mul:int->int->int) ((m:int) div (n:int) div (p:int))
           (p:int))))
          ((int_sub:int->int->int) (m:int)
          ((int_mul:int->int->int) ((m:int) div (n:int)) (n:int)))) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),6,8,14;
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int) div (p:int))
          ((int_mul:int->int->int) (n:int) (p:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int))) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_REM_DIV]),6,8,14,15;
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int))) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [INT_LE_ADD; INT_LE_MUL; INT_LT_IMP_LE; INT_DIVISION]),6,8,14;
          (int_lt:int->int->bool) (((m:int) div (n:int)) rem (p:int))
          ((int_abs:int->int) (p:int)) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [INT_DIVISION]),6,8,14;
          (int_le:int->int->bool)
          ((int_mul:int->int->int) (n:int)
          (((m:int) div (n:int)) rem (p:int)))
          ((int_mul:int->int->int) (n:int)
          ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
          ((int_of_num:num->int)1))) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INT_LE_LMUL_EQ; INT_LE_SUB_LADD; GSYM INT_LT_DISCRETE]),6,8,14,18;
          (int_le:int->int->bool)
          ((int_mul:int->int->int) (n:int)
          (((m:int) div (n:int)) rem (p:int)))
          ((int_mul:int->int->int) (n:int)
          ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
          ((int_of_num:num->int)1))) /\
          (int_lt:int->int->bool) ((m:int) rem (n:int)) (n:int) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INT_LT_REM]),6,8,14,19;
          (int_lt:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
           ((int_of_num:num->int)1)))
          (n:int)) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_LET_ADD2),6,8,14,20;
          (int_le:int->int->bool) (n:int) ((int_abs:int->int) (n:int)) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_abs:int->int) (p:int)) [22]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),6,8,14;
          (int_le:int->int->bool)
          ((int_mul:int->int->int) (n:int)
          ((int_abs:int->int) (p:int)))
          ((int_mul:int->int->int) ((int_abs:int->int) (n:int))
          ((int_abs:int->int) (p:int))) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_LE_RMUL),6,8,14,22;
          (int_le:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
           ((int_of_num:num->int)1)))
          (n:int))
          ((int_abs:int->int)
          ((int_mul:int->int->int) (n:int) (p:int))) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [INT_ARITH (parse_term "n * (p - &1) + n:int = n * p"); INT_ABS_MUL]),6,8,14,23;
          (int_lt:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
           ((int_of_num:num->int)1)))
          (n:int)) /\
          (int_le:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           ((int_sub:int->int->int) ((int_abs:int->int) (p:int))
           ((int_of_num:num->int)1)))
          (n:int))
          ((int_abs:int->int)
          ((int_mul:int->int->int) (n:int) (p:int))) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),6,8,14,21,24;
          (int_lt:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)))
          ((int_abs:int->int)
          ((int_mul:int->int->int) (n:int) (p:int))) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC INT_LTE_TRANS (parse_term "n * (abs p - &1) + n:int")),6,8,14,25;
          (m:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((m:int) div (n:int) div (p:int))
          ((int_mul:int->int->int) (n:int) (p:int)))
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int))) /\
          (int_le:int->int->bool) ((int_of_num:num->int)0)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int))) /\
          (int_lt:int->int->bool)
          ((int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)))
          ((int_abs:int->int)
          ((int_mul:int->int->int) (n:int) (p:int))) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT CONJ_TAC),6,8,14,16,17,26;
          (m:int) div (int_mul:int->int->int) (n:int) (p:int) =
          (m:int) div (n:int) div (p:int) /\
          (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int)
          (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_DIVMOD_UNIQ),6,8,14,27;
          (m:int) div (n:int) div (p:int) =
          (m:int) div (int_mul:int->int->int) (n:int) (p:int) /\
          (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) (n:int)
          (((m:int) div (n:int)) rem (p:int)))
          ((m:int) rem (n:int)) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ]),6,8,14,28;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_MUL_RZERO; INT_DIV_0; INT_REM_0]),6,8,14,29;
        (m:int) div (n:int) div (p:int) =
        (m:int) div (int_mul:int->int->int) (n:int) (p:int) /\
        (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) (n:int)
        (((m:int) div (n:int)) rem (p:int)))
        ((m:int) rem (n:int)) [30]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "p:int = &0")),6,8,9,13;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,8,30;
      ~(int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
      ==> ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
           ==> (m:int) div (n:int) div (p:int) =
               (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
          ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
           ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) (n:int)
               (((m:int) div (n:int)) rem (p:int)))
               ((m:int) rem (n:int))) [31]
      proof
        assume ~(int_lt:int->int->bool) ((int_of_num:num->int)0)
                (n:int) [32];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),6,32;
      ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) div (n:int) div (p:int) =
           (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
      ((int_lt:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
           ((m:int) rem (n:int))) [33]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "&0:int < n")),6,7,31;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INT_MUL_LZERO; INT_DIV_0; INT_REM_0; INT_DIV_ZERO; INT_ADD_LID; INT_LE_LT]),6,33;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n:int = &0")),3,5;
  !(m:int) (n:int) (p:int).
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) div (n:int) div (p:int) =
           (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
      ((int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
           ((m:int) rem (n:int))) [34]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (!(m:int) (n:int) (p:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) div (n:int) div (p:int) =
           (m:int) div (int_mul:int->int->int) (n:int) (p:int)) /\
  (!(m:int) (n:int) (p:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0) (n:int)
       ==> (m:int) rem (int_mul:int->int->int) (n:int) (p:int) =
           (int_add:int->int->int)
           ((int_mul:int->int->int) (n:int)
           (((m:int) div (n:int)) rem (p:int)))
           ((m:int) rem (n:int))) [35]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),34;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n p. &0 <= n ==> (m div n) div p = m div (n * p)) /\\\n   (!m n p. &0 <= n ==> m rem (n * p) = n * (m div n) rem p + m rem n)") (ACCEPT_TAC o CONJUNCT2)),35;
|miz}));;

let INT_DIV_EQ_0 = Miz3_inline.prove
 (`!m n. m div n = &0 <=> n = &0 \/ &0 <= m /\ m < abs n`,
  ("@binding:int.ml:1621:4:INT_DIV_EQ_0:0", {miz|forall m n. m div n = &0 <=> n = &0 \/ &0 <= m /\ m < abs n
proof
  forall m.
      (forall n.
           m div &n = (&0 :int) <=>
           &n = (&0 :int) \/ (&0 :int) <= m /\ m < abs (&n)) /\
      (forall n.
           m div -- &n = (&0 :int) <=>
           -- &n = (&0 :int) \/ (&0 :int) <= m /\ m < abs (-- &n)) [sufficient]
  proof
    forall m n.
        m div &n = (&0 :int) <=>
        &n = (&0 :int) \/ (&0 :int) <= m /\ m < abs (&n) [sufficient2]
    proof
      let m be int;
      let n be num;
      cases;
      suppose n = 0 [case_hyp];
      qed by ASM_REWRITE_TAC [INT_DIV_0; INT_OF_NUM_EQ; INT_ABS_NUM], case_hyp;
      suppose ~(n = 0) [case_hyp2];
        m div &n = &0 <=> &0 <= m /\ m < &n [sufficient3] by ASM_SIMP_TAC
          [GSYM INT_LE_ANTISYM;
          INT_DIV_LE_EQ;
          INT_LE_DIV_EQ;
          CONJ_SYM;
          INT_OF_NUM_LT;
          LE_1;
          INT_ADD_LID;
          INT_MUL_RZERO;
          INT_MUL_RID], case_hyp2;
      qed by ASM_REWRITE_TAC [INT_DIV_0; INT_OF_NUM_EQ; INT_ABS_NUM], case_hyp2, sufficient3;
    end;
  qed by REWRITE_TAC [INT_DIV_RNEG; INT_NEG_EQ_0; INT_ABS_NEG], sufficient2;
qed by GEN_REWRITE_TAC BINDER_CONV [FORALL_INT_CASES], sufficient;
|miz}));;

let INT_REM_EQ_SELF = Miz3_inline.prove
 (`!m n. m rem n = m <=> n = &0 \/ &0 <= m /\ m < abs n`,
  ("@binding:int.ml:1630:4:INT_REM_EQ_SELF:0", {miz|forall m n. m rem n = m <=> n = &0 \/ &0 <= m /\ m < abs n
proof
  forall m n. m div n * n = &0 <=> n = &0 \/ &0 <= m /\ m < abs n [sufficient] by (REWRITE_TAC [INT_DIV_EQ_0; INT_ENTIRE] THEN INT_ARITH_TAC);
qed by REWRITE_TAC [INT_REM_DIV; INT_ARITH `m - x:int = m <=> x = &0`], sufficient;
|miz}));;

let INT_REM_UNIQUE = Miz3_inline.prove
 (`!m n p. m rem n = p <=>
           (n = &0 /\ m = p \/ &0 <= p /\ p < abs n) /\ (m == p) (mod n)`,
  ("@binding:int.ml:1635:4:INT_REM_UNIQUE:0", {miz|forall m n p.
    m rem n = p <=>
    (n = &0 /\ m = p \/ &0 <= p /\ p < abs n) /\ (m == p) (mod n)
proof
  let m n p be int;
  cases;
  suppose n = &0 [case_hyp];
  qed by (ASM_REWRITE_TAC [INT_REM_0; INT_ABS_0; INT_LET_ANTISYM] THEN CONV_TAC INTEGER_RULE), case_hyp;
  suppose ~(n = &0) [case_hyp2];
    m rem n = p
    ==> (n = &0 /\ m = p \/ &0 <= p /\ p < abs n) /\ (m == p) (mod n) [forward]
    proof
      (n = &0 /\ m = m rem n \/ &0 <= m rem n /\ m rem n < abs n) /\
      (m == m rem n) (mod n) [sufficient] by (ASM_SIMP_TAC [INT_DIVISION] THEN REWRITE_TAC [GSYM INT_REM_EQ; INT_REM_REM]), case_hyp2;
    qed by DISCH_THEN ((o) SUBST1_TAC SYM), case_hyp2, sufficient;
    (n = &0 /\ m = p \/ &0 <= p /\ p < abs n) /\ (m == p) (mod n)
    ==> m rem n = p [backward] by ASM_SIMP_TAC [GSYM INT_REM_EQ; INT_REM_EQ_SELF], case_hyp2;
  qed by EQ_TAC, forward, backward;
end;
|miz}));;

let INT_DIV_REM = Miz3_inline.prove
 (`!m n p. &0 <= n ==> (m div n) rem p = (m rem (n * p)) div n`,
  ("@binding:int.ml:1646:4:INT_DIV_REM:0", {miz|forall m n p. &0 <= n ==> (m div n) rem p = (m rem (n * p)) div n
proof
  let m n p be int;
  cases;
  suppose n = &0 [case_hyp];
  qed by ASM_REWRITE_TAC [INT_LE_LT; INT_DIV_0; INT_REM_ZERO], case_hyp;
  suppose ~(n = &0) [case_hyp2];
    &0 < n ==> (m div n) rem p = (m rem (n * p)) div n [sufficient]
    proof
      assume &0 < n [hyp];
      (m div n) rem p = (n * (m div n) rem p + m rem n) div n [sufficient2]
      proof
        (n * (m div n) rem p + m rem n) div n = (m div n) rem p [sufficient3]
        proof
          exists r.
              n * (m div n) rem p + m rem n = (m div n) rem p * n + r /\
              &0 <= r /\
              r < abs n [sufficient4]
          proof
            take m rem n;
          qed by (ASM_SIMP_TAC [INT_DIVISION] THEN REWRITE_TAC [INT_ADD_AC; INT_MUL_AC]), case_hyp2, hyp;
        qed by MATCH_MP_TAC INT_DIV_UNIQ, sufficient4;
      qed by CONV_TAC SYM_CONV, case_hyp2, hyp, sufficient3;
    qed by ASM_SIMP_TAC [INT_REM_MUL_REM; INT_LT_IMP_LE], case_hyp2, hyp, sufficient2;
  qed by ASM_REWRITE_TAC [INT_LE_LT; INT_DIV_0; INT_REM_ZERO], case_hyp2, sufficient;
end;
|miz}));;

let INT_REM_REM_LE = Miz3_inline.prove
 (`!m n p. ~(n = &0) /\ abs n <= abs p ==> m rem n rem p = m rem n`,
  ("@binding:int.ml:1655:4:INT_REM_REM_LE:0", {miz|forall m n p. ~(n = &0) /\ abs n <= abs p ==> m rem n rem p = m rem n
proof
  let m n p be int;
  assume ~(n = &0) /\ abs n <= abs p [hyp];
  p = &0 \/ &0 <= m rem n /\ m rem n < abs p [sufficient]
  proof
    cases;
    suppose p = &0 [case_hyp];
    qed by ASM_REWRITE_TAC [INT_REM_POS_EQ], case_hyp;
    suppose ~(p = &0) [case_hyp2];
      m rem n < abs p [sufficient2] by (TRANS_TAC INT_LTE_TRANS `abs n:int` THEN ASM_MESON_TAC [INT_DIVISION]), hyp, case_hyp2;
    qed by ASM_REWRITE_TAC [INT_REM_POS_EQ], hyp, case_hyp2, sufficient2;
  end;
qed by REWRITE_TAC [INT_REM_EQ_SELF], sufficient;
|miz}));;

let INT_LE_DIV = Miz3_inline.prove
 (`!m n. &0 <= m /\ &0 <= n ==> &0 <= m div n`,
  ("@binding:int.ml:1661:4:INT_LE_DIV:0", {miz|forall m n. &0 <= m /\ &0 <= n ==> &0 <= m div n by REWRITE_TAC [GSYM INT_FORALL_POS; IMP_CONJ; RIGHT_FORALL_IMP_THM; INT_OF_NUM_DIV; INT_POS];
|miz}));;

let INT_LT_DIV = Miz3_inline.prove
 (`!m n. &0 < n /\ n <= m ==> &0 < m div n`,
  ("@binding:int.ml:1666:4:INT_LT_DIV:0", {miz|forall m n. &0 < n /\ n <= m ==> &0 < m div n
proof
  let m n be int;
  assume &0 < n /\ n <= m [hyp];
  &0 <= m div n /\ ~(m div n = &0) [sufficient]
  proof
    thus &0 <= m div n
    proof
      &0 <= m /\ &0 <= n [sufficient2] by ASM_INT_ARITH_TAC, hyp;
    qed by MATCH_MP_TAC INT_LE_DIV, sufficient2;
    thus ~(m div n = &0) by (REWRITE_TAC [INT_DIV_EQ_0] THEN ASM_INT_ARITH_TAC), hyp;
  end;
qed by REWRITE_TAC [INT_ARITH `&0:int < x <=> &0 <= x /\ ~(x = &0)`], sufficient;
|miz}));;

let INT_REM_LE_EQ = Miz3_inline.prove
 (`!m n. m rem n <= m <=> n = &0 \/ &0 <= m`,
  ("@binding:int.ml:1674:4:INT_REM_LE_EQ:0", {miz|forall m n. m rem n <= m <=> n = &0 \/ &0 <= m
proof
  let m n be int;
  cases;
  suppose n = &0 [case_hyp];
  qed by ASM_SIMP_TAC [INT_REM_0; INT_LE_REFL], case_hyp;
  suppose ~(n = &0) [case_hyp2];
    m rem n <= m <=> &0 <= m [sufficient]
    proof
      m rem n <= m ==> &0 <= m [forward] by ASM_MESON_TAC [INT_REM_POS; INT_LE_TRANS], case_hyp2;
      &0 <= m ==> m rem n <= m [backward]
      proof
        forall n m. &0 <= m ==> m rem abs n <= m [sufficient3] by REWRITE_TAC [GSYM INT_FORALL_POS; GSYM INT_FORALL_ABS; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM; MOD_LE];
        &0 <= m ==> m rem abs n <= m [sufficient2] by MAP_EVERY (fun t -> SPEC_TAC (t, t)) [`m:int`; `n:int`], case_hyp2, sufficient3;
      qed by ONCE_REWRITE_TAC [GSYM INT_REM_RABS], sufficient2;
    qed by EQ_TAC, forward, backward;
  qed by ASM_SIMP_TAC [INT_REM_0; INT_LE_REFL], case_hyp2, sufficient;
end;
|miz}));;

let INT_REM_LE = Miz3_inline.prove
 (`!m n p. (n = &0 \/ &0 <= m) /\ m <= p ==> m rem n <= p`,
  ("@binding:int.ml:1684:4:INT_REM_LE:0", {miz|forall m n p. (n = &0 \/ &0 <= m) /\ m <= p ==> m rem n <= p by MESON_TAC [INT_REM_LE_EQ; INT_LE_TRANS];
|miz}));;

let INT_REM_MUL_ADD = Miz3_inline.prove
 (`(!m n p. (m * n + p) rem n = p rem n) /\
   (!m n p. (n * m + p) rem n = p rem n) /\
   (!m n p. (p + m * n) rem n = p rem n) /\
   (!m n p. (p + n * m) rem n = p rem n)`,
  ("@binding:int.ml:1688:4:INT_REM_MUL_ADD:0", {miz|(forall m n p. (m * n + p) rem n = p rem n) /\
(forall m n p. (n * m + p) rem n = p rem n) /\
(forall m n p. (p + m * n) rem n = p rem n) /\
(forall m n p. (p + n * m) rem n = p rem n) by (ONCE_REWRITE_TAC [GSYM INT_ADD_REM] THEN REWRITE_TAC [INT_REM_MUL; INT_ADD_LID; INT_ADD_RID; INT_REM_REM]);
|miz}));;

let INT_DIV_MUL_ADD = Miz3_inline.prove
 (`(!m n p. ~(n = &0) ==> (m * n + p) div n = m + p div n) /\
   (!m n p. ~(n = &0) ==> (n * m + p) div n = m + p div n) /\
   (!m n p. ~(n = &0) ==> (p + m * n) div n = p div n + m) /\
   (!m n p. ~(n = &0) ==> (p + n * m) div n = p div n + m)`,
  ("@binding:int.ml:1696:4:INT_DIV_MUL_ADD:0", {miz|(forall m n p. ~(n = &0) ==> (m * n + p) div n = m + p div n) /\
(forall m n p. ~(n = &0) ==> (n * m + p) div n = m + p div n) /\
(forall m n p. ~(n = &0) ==> (p + m * n) div n = p div n + m) /\
(forall m n p. ~(n = &0) ==> (p + n * m) div n = p div n + m)
proof
  now [branch]
    let m p n be int;
    assume ~(n = &0) [hyp];
    thus (m * n + p) div n = m + p div n
    proof
      exists r. m * n + p = (m + p div n) * n + r /\ &0 <= r /\ r < abs n [sufficient]
      proof
        take p rem n;
        (~(n = &0)
         ==> p = p div n * n + p rem n /\ &0 <= p rem n /\ p rem n < abs n)
        ==> m * n + p = (m + p div n) * n + p rem n /\
            &0 <= p rem n /\
            p rem n < abs n [sufficient2] by (ASM_REWRITE_TAC [] THEN ASM_INT_ARITH_TAC), hyp;
      qed by MP_TAC (SPECL [`p:int`; `n:int`] INT_DIVISION), hyp, sufficient2;
    qed by MATCH_MP_TAC INT_DIV_UNIQ, sufficient;
  end;
  now [branch2]
    let m p n be int;
    assume ~(n = &0) [hyp2];
    thus (n * m + p) div n = m + p div n
    proof
      exists r. n * m + p = (m + p div n) * n + r /\ &0 <= r /\ r < abs n [sufficient3]
      proof
        take p rem n;
        (~(n = &0)
         ==> p = p div n * n + p rem n /\ &0 <= p rem n /\ p rem n < abs n)
        ==> n * m + p = (m + p div n) * n + p rem n /\
            &0 <= p rem n /\
            p rem n < abs n [sufficient4] by (ASM_REWRITE_TAC [] THEN ASM_INT_ARITH_TAC), hyp2;
      qed by MP_TAC (SPECL [`p:int`; `n:int`] INT_DIVISION), hyp2, sufficient4;
    qed by MATCH_MP_TAC INT_DIV_UNIQ, sufficient3;
  end;
  now [branch3]
    let p n m be int;
    assume ~(n = &0) [hyp3];
    thus (p + m * n) div n = p div n + m
    proof
      exists r. p + m * n = (p div n + m) * n + r /\ &0 <= r /\ r < abs n [sufficient5]
      proof
        take p rem n;
        (~(n = &0)
         ==> p = p div n * n + p rem n /\ &0 <= p rem n /\ p rem n < abs n)
        ==> p + m * n = (p div n + m) * n + p rem n /\
            &0 <= p rem n /\
            p rem n < abs n [sufficient6] by (ASM_REWRITE_TAC [] THEN ASM_INT_ARITH_TAC), hyp3;
      qed by MP_TAC (SPECL [`p:int`; `n:int`] INT_DIVISION), hyp3, sufficient6;
    qed by MATCH_MP_TAC INT_DIV_UNIQ, sufficient5;
  end;
  now [branch4]
    let p n m be int;
    assume ~(n = &0) [hyp4];
    thus (p + n * m) div n = p div n + m
    proof
      exists r. p + n * m = (p div n + m) * n + r /\ &0 <= r /\ r < abs n [sufficient7]
      proof
        take p rem n;
        (~(n = &0)
         ==> p = p div n * n + p rem n /\ &0 <= p rem n /\ p rem n < abs n)
        ==> p + n * m = (p div n + m) * n + p rem n /\
            &0 <= p rem n /\
            p rem n < abs n [sufficient8] by (ASM_REWRITE_TAC [] THEN ASM_INT_ARITH_TAC), hyp4;
      qed by MP_TAC (SPECL [`p:int`; `n:int`] INT_DIVISION), hyp4, sufficient8;
    qed by MATCH_MP_TAC INT_DIV_UNIQ, sufficient7;
  end;
qed by REPEAT STRIP_TAC, branch, branch2, branch3, branch4;
|miz}));;

let INT_CONG_DIV2 = Miz3_inline.prove
 (`!a b m n.
      (a == b) (mod (m * n)) ==> (a div m == b div m) (mod n)`,
  ("@binding:int.ml:1706:4:INT_CONG_DIV2:0", {miz|forall a b m n. (a == b) (mod (m * n)) ==> (a div m == b div m) (mod n)
proof
  forall a b n n'.
      (a == b) (mod (&n * n')) ==> (a div &n == b div &n) (mod n') [sufficient2] by SIMP_TAC [GSYM INT_REM_EQ; INT_DIV_REM; INT_POS];
  forall a b.
      (forall n n'.
           (a == b) (mod (&n * n')) ==> (a div &n == b div &n) (mod n')) /\
      (forall n n'.
           (a == b) (mod (-- &n * n'))
           ==> (a div -- &n == b div -- &n) (mod n')) [sufficient] by REWRITE_TAC
    [INT_DIV_RNEG;
    INT_MUL_LNEG;
    INTEGER_RULE `(--a:int == --b) (mod n) <=> (a == b) (mod n)`;
    INTEGER_RULE `(a:int == b) (mod(--n)) <=> (a == b) (mod n)`], sufficient2;
qed by GEN_REWRITE_TAC (funpow 2 BINDER_CONV) [FORALL_INT_CASES], sufficient;
|miz}));;

let INT_REM_2_CASES = Miz3_inline.prove
 (`!n. n rem &2 = &0 \/ n rem &2 = &1`,
  ("@binding:int.ml:1715:4:INT_REM_2_CASES:0", {miz|forall n. n rem &2 = &0 \/ n rem &2 = &1
proof
  let n be int;
qed by (MP_TAC (SPECL [`n:int`; `&2:int`] INT_DIVISION) THEN INT_ARITH_TAC);
|miz}));;

let NOT_INT_REM_2 = Miz3_inline.prove
 (`(!n. ~(n rem &2 = &0) <=> n rem &2 = &1) /\
   (!n. ~(n rem &2 = &1) <=> n rem &2 = &0)`,
  ("@binding:int.ml:1720:4:NOT_INT_REM_2:0", {miz|(forall n. ~(n rem &2 = &0) <=> n rem &2 = &1) /\
(forall n. ~(n rem &2 = &1) <=> n rem &2 = &0)
proof
  forall n.
      n rem &2 = &0 \/ n rem &2 = &1
      ==> (~(n rem &2 = &0) <=> n rem &2 = &1) /\
          (~(n rem &2 = &1) <=> n rem &2 = &0) [sufficient3] by INT_ARITH_TAC;
  (forall n. n rem &2 = &0 \/ n rem &2 = &1)
  ==> (forall n.
           (~(n rem &2 = &0) <=> n rem &2 = &1) /\
           (~(n rem &2 = &1) <=> n rem &2 = &0)) [sufficient2] by MATCH_MP_TAC MONO_FORALL, sufficient3;
  forall n.
      (~(n rem &2 = &0) <=> n rem &2 = &1) /\
      (~(n rem &2 = &1) <=> n rem &2 = &0) [sufficient] by MP_TAC INT_REM_2_CASES, sufficient2;
qed by REWRITE_TAC [AND_FORALL_THM], sufficient;
|miz}));;

let INT_REM_2_DIVIDES = Miz3_inline.prove
 (`(!n. n rem &2 = &0 <=> &2 divides n) /\
   (!n. n rem &2 = &1 <=> ~(&2 divides n))`,
  ("@binding:int.ml:1726:4:INT_REM_2_DIVIDES:0", {miz|(forall n. n rem &2 = &0 <=> &2 divides n) /\
(forall n. n rem &2 = &1 <=> ~(&2 divides n)) by REWRITE_TAC [GSYM (CONJUNCT1 NOT_INT_REM_2); INT_REM_EQ_0];
|miz}));;

let INT_REM_2_EXPAND = Miz3_inline.prove
 (`!x. x rem &2 = if &2 divides x then &0 else &1`,
  ("@binding:int.ml:1732:4:INT_REM_2_EXPAND:0", {miz|forall x. x rem &2 = (if &2 divides x then &0 else &1) by MESON_TAC [INT_REM_2_DIVIDES];
|miz}));;

let INT_REM_2_NEG = Miz3_inline.prove
 (`!x. --x rem &2 = x rem &2`,
  ("@binding:int.ml:1736:4:INT_REM_2_NEG:0", {miz|forall x. --x rem &2 = x rem &2
proof
  let x be int;
qed by REWRITE_TAC [INT_REM_2_EXPAND; INTEGER_RULE `(a:int) divides --x <=> a divides x`];
|miz}));;

let INT_DIVIDES_DIV_SELF = Miz3_inline.prove
 (`!n d. d divides n ==> n div d divides n`,
  ("@binding:int.ml:1741:4:INT_DIVIDES_DIV_SELF:0", {miz|forall n d. d divides n ==> n div d divides n by MESON_TAC [INT_MUL_DIV_EQ; int_divides];
|miz}));;

let INT_DIV_BY_DIV = Miz3_inline.prove
 (`!m n:int. ~(n = &0) /\ m divides n ==> n div (n div m) = m`,
  ("@binding:int.ml:1745:4:INT_DIV_BY_DIV:0", {miz|forall m n. ~(n = &0) /\ m divides n ==> n div (n div m) = m by MESON_TAC
  [INT_DIVIDES_DIV_SELF;
  INT_MUL_DIV_EQ;
  INT_RING `a * x:int = n /\ a * y = n /\ ~(n = &0) ==> x = y`];
|miz}));;

let INT_DIVIDES_DIV_DIVIDES = Miz3_inline.prove
 (`!n d e. d divides n /\ (n = &0 ==> e = &0)
           ==> (n div d divides e <=> n divides d * e)`,
  ("@binding:int.ml:1750:4:INT_DIVIDES_DIV_DIVIDES:0", {miz|forall n d e.
    d divides n /\ (n = &0 ==> e = &0)
    ==> (n div d divides e <=> n divides d * e)
proof
  let n d e be int;
  d * n div d = n /\ (n = &0 ==> e = &0)
  ==> (n div d divides e <=> n divides d * e) [sufficient]
  proof
    cases;
    suppose e = &0 [case_hyp];
    qed by (ASM_REWRITE_TAC [] THEN INTEGER_TAC), case_hyp;
    suppose ~(e = &0) [case_hyp2];
    qed by (ASM_REWRITE_TAC [] THEN INTEGER_TAC), case_hyp2;
  end;
qed by GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [GSYM (CONJUNCT1 INT_MUL_DIV_EQ)], sufficient;
|miz}));;

let INT_DIVIDES_DIVIDES_DIV = Miz3_inline.prove
 (`!n d e. d divides n ==> (e divides (n div d) <=> (d * e) divides n)`,
  ("@binding:int.ml:1757:4:INT_DIVIDES_DIVIDES_DIV:0", {miz|forall n d e. d divides n ==> (e divides n div d <=> d * e divides n)
proof
  let n d e be int;
  d * n div d = n ==> (e divides n div d <=> d * e divides n) [sufficient]
  proof
    cases;
    suppose d = &0 [case_hyp];
    qed by (ASM_REWRITE_TAC [INT_DIV_ZERO; INT_DIV_0] THEN INTEGER_TAC), case_hyp;
    suppose ~(d = &0) [case_hyp2];
    qed by INTEGER_TAC, case_hyp2;
  end;
qed by GEN_REWRITE_TAC LAND_CONV [GSYM (CONJUNCT1 INT_MUL_DIV_EQ)], sufficient;
|miz}));;

let INT_DIVIDES_DIVIDES_DIV_EQ = Miz3_inline.prove
 (`!n d e. d divides n /\ e divides (n div d) <=> (d * e) divides n`,
  ("@binding:int.ml:1764:4:INT_DIVIDES_DIVIDES_DIV_EQ:0", {miz|forall n d e. d divides n /\ e divides n div d <=> d * e divides n
proof
  let n d e be int;
  (d * e divides n ==> d divides n) /\
  (d divides n ==> (e divides n div d <=> d * e divides n)) [sufficient] by (REWRITE_TAC [INT_DIVIDES_DIVIDES_DIV] THEN INTEGER_TAC);
qed by MATCH_MP_TAC
  (TAUT `(r ==> p) /\ (p ==> (q <=> r)) ==> (p /\ q <=> r)`), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Arithmetic operations also on div and rem, hence the whole lot.           *)
(* ------------------------------------------------------------------------- *)

let INT_DIV_CONV,INT_REM_CONV =
  let pth = Miz3_inline.prove
   (`q * n + r = m ==> &0 <= r ==> r < abs n ==> m div n = q /\ m rem n = r`,
    ("@binding:int.ml:1775:12:__miz3_local_77676:0", {miz|parameter q m n r be int;
q * n + r = m ==> &0 <= r ==> r < abs n ==> m div n = q /\ m rem n = r by MESON_TAC [INT_DIVMOD_UNIQ];
|miz}))
  and m = `m:int` and n = `n:int` and q = `q:int` and r = `r:int`
  and dtm = `(div)` and mtm = `(rem)` in
  let emod_num x y =
    let r = mod_num x y in
    if r </ num 0 then r +/ abs_num y else r in
  let equo_num x y = quo_num (x -/ emod_num x y) y in
  let INT_DIVMOD_CONV x y =
    let k = equo_num x y
    and l = emod_num x y in
    let th0 = INST [mk_intconst x,m; mk_intconst y,n;
                    mk_intconst k,q; mk_intconst l,r] pth in
    let tm0 = lhand(lhand(concl th0)) in
    let th1 = (LAND_CONV INT_MUL_CONV THENC INT_ADD_CONV) tm0 in
    let th2 = MP th0 th1 in
    let tm2 = lhand(concl th2) in
    let th3 = MP th2 (EQT_ELIM(INT_LE_CONV tm2)) in
    let tm3 = lhand(concl th3) in
    MP th3 (EQT_ELIM((RAND_CONV INT_ABS_CONV THENC INT_LT_CONV) tm3)) in
  (fun tm -> try let l,r = dest_binop dtm tm in
                 CONJUNCT1(INT_DIVMOD_CONV (dest_intconst l) (dest_intconst r))
             with Failure _ -> failwith "INT_DIV_CONV"),
  (fun tm -> try let l,r = dest_binop mtm tm in
                 CONJUNCT2(INT_DIVMOD_CONV (dest_intconst l) (dest_intconst r))
             with Failure _ -> failwith "INT_MOD_CONV");;

let int_red_conv_list =
    [`x <= y`,INT_LE_CONV;
     `x < y`,INT_LT_CONV;
     `x >= y`,INT_GE_CONV;
     `x > y`,INT_GT_CONV;
     `x:int = y`,INT_EQ_CONV;
     `--x`,CHANGED_CONV INT_NEG_CONV;
     `int_sgn(x)`,INT_SGN_CONV;
     `abs(x)`,INT_ABS_CONV;
     `x + y`,INT_ADD_CONV;
     `x - y`,INT_SUB_CONV;
     `x * y`,INT_MUL_CONV;
     `x div y`,INT_DIV_CONV;
     `x rem y`,INT_REM_CONV;
     `x pow n`,INT_POW_CONV;
     `max x y`,INT_MAX_CONV;
     `min x y`,INT_MIN_CONV];;

let INT_RED_CONV =
  let gconv_net = itlist (uncurry net_of_conv) int_red_conv_list
    (basic_net()) in
  REWRITES_CONV gconv_net;;

let INT_REDUCE_CONV = DEPTH_CONV INT_RED_CONV;;

let int_compute_add_convs =
  let convlist = map (fun pat,the_conv ->
    let c,args = strip_comb pat in (c,length args,the_conv))
    int_red_conv_list in
  fun (compset:Compute.compset) ->
    itlist (fun newc () -> Compute.add_conv newc compset) convlist ();;

let INT_COMPUTE_CONV =
  let cs = Compute.bool_compset () in
  Compute.set_skip cs `COND: bool -> A -> A -> A` (Some 1);
  int_compute_add_convs cs;
  Compute.WEAK_CBV_CONV cs;;

(* ------------------------------------------------------------------------- *)
(* Integer analogs of the usual even/odd combining theorems EVEN_ADD etc.    *)
(* ------------------------------------------------------------------------- *)

let INT_2_DIVIDES_ADD = Miz3_inline.prove
 (`!m n:int. &2 divides (m + n) <=> (&2 divides m <=> &2 divides n)`,
  ("@binding:int.ml:1845:4:INT_2_DIVIDES_ADD:0", {miz|forall m n. &2 divides m + n <=> &2 divides m <=> &2 divides n
proof
  let m n be int;
  (m + n) rem &2 = &0 <=> m rem &2 = &0 <=> n rem &2 = &0 [sufficient]
  proof
    (m rem &2 + n rem &2) rem &2 = &0 <=> m rem &2 = &0 <=> n rem &2 = &0 [sufficient2]
    proof
      now [first]
        assume m rem &2 = &0 [hyp];
        thus (m rem &2 + n rem &2) rem &2 = &0 <=> m rem &2 = &0 <=> n rem &2 = &0
        proof
          now [first2]
            assume n rem &2 = &0 [hyp2];
            thus (m rem &2 + n rem &2) rem &2 = &0 <=> m rem &2 = &0 <=> n rem &2 = &0 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp, hyp2;
          end;
          now [second]
            assume n rem &2 = &1 [hyp3];
            thus (m rem &2 + n rem &2) rem &2 = &0 <=> m rem &2 = &0 <=> n rem &2 = &0 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp, hyp3;
          end;
        qed by DISJ_CASES_TAC (SPEC `n:int` INT_REM_2_CASES), hyp, first2, second;
      end;
      now [second2]
        assume m rem &2 = &1 [hyp4];
        thus (m rem &2 + n rem &2) rem &2 = &0 <=> m rem &2 = &0 <=> n rem &2 = &0
        proof
          now [first3]
            assume n rem &2 = &0 [hyp5];
            thus (m rem &2 + n rem &2) rem &2 = &0 <=> m rem &2 = &0 <=> n rem &2 = &0 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp4, hyp5;
          end;
          now [second3]
            assume n rem &2 = &1 [hyp6];
            thus (m rem &2 + n rem &2) rem &2 = &0 <=> m rem &2 = &0 <=> n rem &2 = &0 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp4, hyp6;
          end;
        qed by DISJ_CASES_TAC (SPEC `n:int` INT_REM_2_CASES), hyp4, first3, second3;
      end;
    qed by DISJ_CASES_TAC (SPEC `m:int` INT_REM_2_CASES), first, second2;
  qed by ONCE_REWRITE_TAC [GSYM INT_ADD_REM], sufficient2;
qed by REWRITE_TAC [GSYM INT_REM_2_DIVIDES], sufficient;
|miz}));;

let INT_2_DIVIDES_SUB = Miz3_inline.prove
 (`!m n:int. &2 divides (m - n) <=> (&2 divides m <=> &2 divides n)`,
  ("@binding:int.ml:1853:4:INT_2_DIVIDES_SUB:0", {miz|forall m n. &2 divides m - n <=> &2 divides m <=> &2 divides n
proof
  let m n be int;
  (m - n) rem &2 = &0 <=> m rem &2 = &0 <=> n rem &2 = &0 [sufficient]
  proof
    (m rem &2 - n rem &2) rem &2 = &0 <=> m rem &2 = &0 <=> n rem &2 = &0 [sufficient2]
    proof
      now [first]
        assume m rem &2 = &0 [hyp];
        thus (m rem &2 - n rem &2) rem &2 = &0 <=> m rem &2 = &0 <=> n rem &2 = &0
        proof
          now [first2]
            assume n rem &2 = &0 [hyp2];
            thus (m rem &2 - n rem &2) rem &2 = &0 <=> m rem &2 = &0 <=> n rem &2 = &0 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp, hyp2;
          end;
          now [second]
            assume n rem &2 = &1 [hyp3];
            thus (m rem &2 - n rem &2) rem &2 = &0 <=> m rem &2 = &0 <=> n rem &2 = &0 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp, hyp3;
          end;
        qed by DISJ_CASES_TAC (SPEC `n:int` INT_REM_2_CASES), hyp, first2, second;
      end;
      now [second2]
        assume m rem &2 = &1 [hyp4];
        thus (m rem &2 - n rem &2) rem &2 = &0 <=> m rem &2 = &0 <=> n rem &2 = &0
        proof
          now [first3]
            assume n rem &2 = &0 [hyp5];
            thus (m rem &2 - n rem &2) rem &2 = &0 <=> m rem &2 = &0 <=> n rem &2 = &0 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp4, hyp5;
          end;
          now [second3]
            assume n rem &2 = &1 [hyp6];
            thus (m rem &2 - n rem &2) rem &2 = &0 <=> m rem &2 = &0 <=> n rem &2 = &0 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp4, hyp6;
          end;
        qed by DISJ_CASES_TAC (SPEC `n:int` INT_REM_2_CASES), hyp4, first3, second3;
      end;
    qed by DISJ_CASES_TAC (SPEC `m:int` INT_REM_2_CASES), first, second2;
  qed by ONCE_REWRITE_TAC [GSYM INT_SUB_REM], sufficient2;
qed by REWRITE_TAC [GSYM INT_REM_2_DIVIDES], sufficient;
|miz}));;

let INT_2_DIVIDES_MUL = Miz3_inline.prove
 (`!m n:int. &2 divides (m * n) <=> &2 divides m \/ &2 divides n`,
  ("@binding:int.ml:1861:4:INT_2_DIVIDES_MUL:0", {miz|forall m n. &2 divides m * n <=> &2 divides m \/ &2 divides n
proof
  let m n be int;
  (m * n) rem &2 = &0 <=> m rem &2 = &0 \/ n rem &2 = &0 [sufficient]
  proof
    (m rem &2 * n rem &2) rem &2 = &0 <=> m rem &2 = &0 \/ n rem &2 = &0 [sufficient2]
    proof
      now [first]
        assume m rem &2 = &0 [hyp];
        thus (m rem &2 * n rem &2) rem &2 = &0 <=> m rem &2 = &0 \/ n rem &2 = &0
        proof
          now [first2]
            assume n rem &2 = &0 [hyp2];
            thus (m rem &2 * n rem &2) rem &2 = &0 <=> m rem &2 = &0 \/ n rem &2 = &0 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp, hyp2;
          end;
          now [second]
            assume n rem &2 = &1 [hyp3];
            thus (m rem &2 * n rem &2) rem &2 = &0 <=> m rem &2 = &0 \/ n rem &2 = &0 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp, hyp3;
          end;
        qed by DISJ_CASES_TAC (SPEC `n:int` INT_REM_2_CASES), hyp, first2, second;
      end;
      now [second2]
        assume m rem &2 = &1 [hyp4];
        thus (m rem &2 * n rem &2) rem &2 = &0 <=> m rem &2 = &0 \/ n rem &2 = &0
        proof
          now [first3]
            assume n rem &2 = &0 [hyp5];
            thus (m rem &2 * n rem &2) rem &2 = &0 <=> m rem &2 = &0 \/ n rem &2 = &0 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp4, hyp5;
          end;
          now [second3]
            assume n rem &2 = &1 [hyp6];
            thus (m rem &2 * n rem &2) rem &2 = &0 <=> m rem &2 = &0 \/ n rem &2 = &0 by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp4, hyp6;
          end;
        qed by DISJ_CASES_TAC (SPEC `n:int` INT_REM_2_CASES), hyp4, first3, second3;
      end;
    qed by DISJ_CASES_TAC (SPEC `m:int` INT_REM_2_CASES), first, second2;
  qed by ONCE_REWRITE_TAC [GSYM INT_MUL_REM], sufficient2;
qed by REWRITE_TAC [GSYM INT_REM_2_DIVIDES], sufficient;
|miz}));;

let INT_2_DIVIDES_POW = Miz3_inline.prove
 (`!n k. &2 divides (n pow k) <=> &2 divides n /\ ~(k = 0)`,
  ("@binding:int.ml:1869:4:INT_2_DIVIDES_POW:0", {miz|forall n k. &2 divides n pow k <=> &2 divides n /\ ~(k = 0)
proof
  let n be int;
  &2 divides n pow 0 <=> &2 divides n /\ ~(0 = 0) [base]
  proof
    ~(&2 divides &1) [sufficient] by (REWRITE_TAC [GSYM (CONJUNCT2 INT_REM_2_DIVIDES)] THEN CONV_TAC INT_REDUCE_CONV);
  qed by REWRITE_TAC [INT_POW], sufficient;
  now [step]
    let k be num;
    assume &2 divides n pow k <=> &2 divides n /\ ~(k = 0) [hyp];
    thus &2 divides n pow SUC k <=> &2 divides n /\ ~(SUC k = 0)
    proof
      &2 divides n * n pow k <=> &2 divides n /\ ~(SUC k = 0) [sufficient2] by (ASM_REWRITE_TAC [INT_2_DIVIDES_MUL; NOT_SUC] THEN CONV_TAC TAUT), hyp;
    qed by REWRITE_TAC [INT_POW], sufficient2;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Pushing and pulling to combine nested rem terms into a single rem.        *)
(* ------------------------------------------------------------------------- *)

let INT_REM_DOWN_CONV =
  let addmul_conv = GEN_REWRITE_CONV I
    [GSYM INT_NEG_REM; GSYM INT_ADD_REM; GSYM INT_SUB_REM;
     GSYM INT_MUL_REM; GSYM INT_POW_REM]
  and mod_conv = GEN_REWRITE_CONV I [INT_REM_REM] in
  let rec downconv tm =
   ((addmul_conv THENC LAND_CONV downconv) ORELSEC
    (mod_conv THENC downconv) ORELSEC
    SUB_CONV downconv) tm
  and upconv =
    GEN_REWRITE_CONV DEPTH_CONV
     [INT_NEG_REM; INT_ADD_REM; INT_SUB_REM; INT_MUL_REM;
      INT_POW_REM; INT_REM_REM] in
  downconv THENC upconv;;

(* ------------------------------------------------------------------------- *)
(* Reduction of (a pow k) rem n keeping intermediates reduced.               *)
(* ------------------------------------------------------------------------- *)

let INT_POW_REM_CONV =
  let pth_0,pth_1 = (CONJ_PAIR o prove)
   (`((&m pow k) rem &n = &(m EXP k MOD n) /\
      (&m pow k) rem (-- &n) = &(m EXP k MOD n)) /\
     ((-- &m pow k) rem &n =
      if EVEN k then &(m EXP k MOD n) else (-- &(m EXP k MOD n)) rem &n) /\
     ((-- &m pow k) rem (-- &n) =
      if EVEN k then &(m EXP k MOD n) else (-- &(m EXP k MOD n)) rem &n)`,
    REWRITE_TAC[INT_REM_RNEG; INT_POW_NEG] THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN REFL_TAC) in
  let conv =
    (GEN_REWRITE_CONV I [pth_0] THENC RAND_CONV EXP_MOD_CONV) ORELSEC
    (GEN_REWRITE_CONV I [pth_1] THENC
     RATOR_CONV(LAND_CONV NUM_EVEN_CONV) THENC
     GEN_REWRITE_CONV I [COND_CLAUSES] THENC
     (RAND_CONV EXP_MOD_CONV ORELSEC
      (LAND_CONV
       (RAND_CONV(RAND_CONV EXP_MOD_CONV THENC TRY_CONV INT_NEG_CONV)) THENC
        INT_REM_CONV))) in
  fun tm ->
    match tm with
      Comb(Comb(Const("rem",_),
                Comb(Comb(Const("int_pow",_),m),k)),n)
      when is_intconst m && is_numeral k && is_intconst n -> conv tm
  | _ -> failwith "INT_POW_REM_CONV";;

(* ------------------------------------------------------------------------- *)
(* Existence of integer gcd, and the Bezout identity.                        *)
(* ------------------------------------------------------------------------- *)

let WF_INT_MEASURE = Miz3_inline.prove
 (`!P m. (!x. &0 <= m(x)) /\ (!x. (!y. m(y) < m(x) ==> P(y)) ==> P(x))
         ==> !x:A. P(x)`,
  ("@binding:int.ml:1932:4:WF_INT_MEASURE:0", {miz|!P (m:A->int). ((forall x. &0 <= m x) /\
(forall x. (forall y. m y < m x ==> P y) ==> P x)
==> (forall x. P x))
proof
  let P be A->bool;
  let m be A->int;
  assume (forall x. &0 <= m x) /\
  (forall x. (forall y. m y < m x ==> P y) ==> P x) [hyp];
  let x be A;
  forall n x. m x = &n ==> P x [first]
  proof
    forall n.
        (forall m'. m' < n ==> (forall x. m x = &m' ==> P x))
        ==> (forall x. m x = &n ==> P x) [sufficient] by (REWRITE_TAC [GSYM INT_OF_NUM_LT; INT_FORALL_POS] THEN ASM_MESON_TAC []), hyp;
  qed by MATCH_MP_TAC num_WF, sufficient;
  (forall n x. m x = &n ==> P x) ==> P x [second] by (REWRITE_TAC [GSYM INT_OF_NUM_LT; INT_FORALL_POS] THEN ASM_MESON_TAC []), hyp;
qed by SUBGOAL_THEN
  `!(n:num) (x:A).
    (m:A->int) (x:A) = (int_of_num:num->int)(n:num) ==> (P:A->bool) (x:A)`
  MP_TAC, hyp, first, second;
|miz}));;

let WF_INT_MEASURE_2 = Miz3_inline.prove
 (`!P m. (!x y. &0 <= m x y) /\
         (!x y. (!x' y'. m x' y' < m x y ==> P x' y') ==> P x y)
         ==> !x:A y:B. P x y`,
  ("@binding:int.ml:1939:4:WF_INT_MEASURE_2:0", {miz|!P (m:A->B->int). ((forall x y. &0 <= m x y) /\
(forall x y. (forall x' y'. m x' y' < m x y ==> P x' y') ==> P x y)
==> (forall x y. P x y)) by REWRITE_TAC [FORALL_UNCURRY; GSYM FORALL_PAIR_THM; WF_INT_MEASURE];
|miz}));;

let INT_GCD_EXISTS = Miz3_inline.prove
 (`!a b. ?d. d divides a /\ d divides b /\ ?x y. d = a * x + b * y`,
  ("@binding:int.ml:1945:4:INT_GCD_EXISTS:0", {miz|!(a:int) (b:int).
    ?(d:int).
        (int_divides:int->int->bool) (d:int) (a:int) /\
        (int_divides:int->int->bool) (d:int) (b:int) /\
        (?(x:int) (y:int).
             (d:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (a:int) (x:int))
             ((int_mul:int->int->int) (b:int) (y:int))) [1]
proof
  !(a:int) (b:int).
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_add:int->int->int) ((int_abs:int->int) (a:int))
      ((int_abs:int->int) (b:int))) [2]
  proof
    let a b be int;
  qed by INT_ARITH_TAC;
  !(a:int) (b:int).
      (!(x':int) (y':int).
           (int_lt:int->int->bool)
           ((int_add:int->int->int) ((int_abs:int->int) (x':int))
           ((int_abs:int->int) (y':int)))
           ((int_add:int->int->int) ((int_abs:int->int) (a:int))
           ((int_abs:int->int) (b:int)))
           ==> (?(d:int).
                    (int_divides:int->int->bool) (d:int) (x':int) /\
                    (int_divides:int->int->bool) (d:int) (y':int) /\
                    (?(x:int) (y:int).
                         (d:int) =
                         (int_add:int->int->int)
                         ((int_mul:int->int->int) (x':int) (x:int))
                         ((int_mul:int->int->int) (y':int) (y:int)))))
      ==> (?(d:int).
               (int_divides:int->int->bool) (d:int) (a:int) /\
               (int_divides:int->int->bool) (d:int) (b:int) /\
               (?(x:int) (y:int).
                    (d:int) =
                    (int_add:int->int->int)
                    ((int_mul:int->int->int) (a:int) (x:int))
                    ((int_mul:int->int->int) (b:int) (y:int)))) [3]
  proof
    let a b be int;
    assume !(x':int) (y':int).
               (int_lt:int->int->bool)
               ((int_add:int->int->int) ((int_abs:int->int) (x':int))
               ((int_abs:int->int) (y':int)))
               ((int_add:int->int->int) ((int_abs:int->int) (a:int))
               ((int_abs:int->int) (b:int)))
               ==> (?(d:int).
                        (int_divides:int->int->bool) (d:int) (x':int) /\
                        (int_divides:int->int->bool) (d:int) (y':int) /\
                        (?(x:int) (y:int).
                             (d:int) =
                             (int_add:int->int->int)
                             ((int_mul:int->int->int) (x':int) (x:int))
                             ((int_mul:int->int->int) (y':int) (y:int)))) [4];
    (a:int) = (int_of_num:num->int)0
    ==> (?(d:int).
             (int_divides:int->int->bool) (d:int) (a:int) /\
             (int_divides:int->int->bool) (d:int) (b:int) /\
             (?(x:int) (y:int).
                  (d:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [5]
    proof
      assume (a:int) = (int_of_num:num->int)0 [6];
      ?(d:int).
          (int_divides:int->int->bool) (d:int) (b:int) /\
          (?(y:int). (d:int) = (int_mul:int->int->int) (b:int) (y:int)) [7] by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC
  [INTEGER_RULE (parse_term "(int_divides:int->int->bool) (d:int) (d:int)");
  INT_MUL_RID]),4,6;
      ?(d:int).
          (int_divides:int->int->bool) (d:int) (b:int) /\
          (?(x:int) (y:int).
               (d:int) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) ((int_of_num:num->int)0)
               (x:int))
               ((int_mul:int->int->int) (b:int) (y:int))) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INT_MUL_LZERO; INT_ADD_LID; INT_ADD_RID]),4,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [INTEGER_RULE (parse_term "d divides &0")]),4,6,8;
    (b:int) = (int_of_num:num->int)0
    ==> (?(d:int).
             (int_divides:int->int->bool) (d:int) (a:int) /\
             (int_divides:int->int->bool) (d:int) (b:int) /\
             (?(x:int) (y:int).
                  (d:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [9]
    proof
      assume (b:int) = (int_of_num:num->int)0 [10];
      ?(d:int).
          (int_divides:int->int->bool) (d:int) (a:int) /\
          (?(x:int). (d:int) = (int_mul:int->int->int) (a:int) (x:int)) [11] by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC
  [INTEGER_RULE (parse_term "(int_divides:int->int->bool) (d:int) (d:int)");
  INT_MUL_RID]),4,10;
      ?(d:int).
          (int_divides:int->int->bool) (d:int) (a:int) /\
          (?(x:int) (y:int).
               (d:int) =
               (int_add:int->int->int)
               ((int_mul:int->int->int) (a:int) (x:int))
               ((int_mul:int->int->int) ((int_of_num:num->int)0)
               (y:int))) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INT_MUL_LZERO; INT_ADD_LID; INT_ADD_RID]),4,10,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [INTEGER_RULE (parse_term "d divides &0")]),4,10,12;
    (a:int) = (int_of_num:num->int)0 \/
    (b:int) = (int_of_num:num->int)0
    ==> (?(d:int).
             (int_divides:int->int->bool) (d:int) (a:int) /\
             (int_divides:int->int->bool) (d:int) (b:int) /\
             (?(x:int) (y:int).
                  (d:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [13]
      by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),4,5,9;
    !(d:int).
        (int_divides:int->int->bool) (d:int)
        ((int_sub:int->int->int) (a:int) (b:int)) /\
        (int_divides:int->int->bool) (d:int) (b:int) /\
        (?(x:int) (y:int).
             (d:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int)
              ((int_sub:int->int->int) (a:int) (b:int))
             (x:int))
             ((int_mul:int->int->int) (b:int) (y:int)))
        ==> (int_divides:int->int->bool) (d:int) (a:int) /\
            (int_divides:int->int->bool) (d:int) (b:int) /\
            (?(x:int) (y:int).
                 (d:int) =
                 (int_add:int->int->int)
                 ((int_mul:int->int->int) (a:int) (x:int))
                 ((int_mul:int->int->int) (b:int) (y:int))) [14]
      by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),4;
    (?(d:int).
         (int_divides:int->int->bool) (d:int)
         ((int_sub:int->int->int) (a:int) (b:int)) /\
         (int_divides:int->int->bool) (d:int) (b:int) /\
         (?(x:int) (y:int).
              (d:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int)
               ((int_sub:int->int->int) (a:int) (b:int))
              (x:int))
              ((int_mul:int->int->int) (b:int) (y:int))))
    ==> (?(d:int).
             (int_divides:int->int->bool) (d:int) (a:int) /\
             (int_divides:int->int->bool) (d:int) (b:int) /\
             (?(x:int) (y:int).
                  (d:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),4,14;
    !(d:int).
        (int_divides:int->int->bool) (d:int)
        ((int_add:int->int->int) (a:int) (b:int)) /\
        (int_divides:int->int->bool) (d:int) (b:int) /\
        (?(x:int) (y:int).
             (d:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int)
              ((int_add:int->int->int) (a:int) (b:int))
             (x:int))
             ((int_mul:int->int->int) (b:int) (y:int)))
        ==> (int_divides:int->int->bool) (d:int) (a:int) /\
            (int_divides:int->int->bool) (d:int) (b:int) /\
            (?(x:int) (y:int).
                 (d:int) =
                 (int_add:int->int->int)
                 ((int_mul:int->int->int) (a:int) (x:int))
                 ((int_mul:int->int->int) (b:int) (y:int))) [16]
      by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),4;
    (?(d:int).
         (int_divides:int->int->bool) (d:int)
         ((int_add:int->int->int) (a:int) (b:int)) /\
         (int_divides:int->int->bool) (d:int) (b:int) /\
         (?(x:int) (y:int).
              (d:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int)
               ((int_add:int->int->int) (a:int) (b:int))
              (x:int))
              ((int_mul:int->int->int) (b:int) (y:int))))
    ==> (?(d:int).
             (int_divides:int->int->bool) (d:int) (a:int) /\
             (int_divides:int->int->bool) (d:int) (b:int) /\
             (?(x:int) (y:int).
                  (d:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),4,16;
    !(d:int).
        (int_divides:int->int->bool) (d:int) (a:int) /\
        (int_divides:int->int->bool) (d:int)
        ((int_sub:int->int->int) (b:int) (a:int)) /\
        (?(x:int) (y:int).
             (d:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (a:int) (x:int))
             ((int_mul:int->int->int)
              ((int_sub:int->int->int) (b:int) (a:int))
             (y:int)))
        ==> (int_divides:int->int->bool) (d:int) (a:int) /\
            (int_divides:int->int->bool) (d:int) (b:int) /\
            (?(x:int) (y:int).
                 (d:int) =
                 (int_add:int->int->int)
                 ((int_mul:int->int->int) (a:int) (x:int))
                 ((int_mul:int->int->int) (b:int) (y:int))) [18]
      by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),4;
    (?(d:int).
         (int_divides:int->int->bool) (d:int) (a:int) /\
         (int_divides:int->int->bool) (d:int)
         ((int_sub:int->int->int) (b:int) (a:int)) /\
         (?(x:int) (y:int).
              (d:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) (a:int) (x:int))
              ((int_mul:int->int->int)
               ((int_sub:int->int->int) (b:int) (a:int))
              (y:int))))
    ==> (?(d:int).
             (int_divides:int->int->bool) (d:int) (a:int) /\
             (int_divides:int->int->bool) (d:int) (b:int) /\
             (?(x:int) (y:int).
                  (d:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),4,18;
    !(d:int).
        (int_divides:int->int->bool) (d:int) (a:int) /\
        (int_divides:int->int->bool) (d:int)
        ((int_add:int->int->int) (b:int) (a:int)) /\
        (?(x:int) (y:int).
             (d:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (a:int) (x:int))
             ((int_mul:int->int->int)
              ((int_add:int->int->int) (b:int) (a:int))
             (y:int)))
        ==> (int_divides:int->int->bool) (d:int) (a:int) /\
            (int_divides:int->int->bool) (d:int) (b:int) /\
            (?(x:int) (y:int).
                 (d:int) =
                 (int_add:int->int->int)
                 ((int_mul:int->int->int) (a:int) (x:int))
                 ((int_mul:int->int->int) (b:int) (y:int))) [20]
      by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),4;
    (?(d:int).
         (int_divides:int->int->bool) (d:int) (a:int) /\
         (int_divides:int->int->bool) (d:int)
         ((int_add:int->int->int) (b:int) (a:int)) /\
         (?(x:int) (y:int).
              (d:int) =
              (int_add:int->int->int)
              ((int_mul:int->int->int) (a:int) (x:int))
              ((int_mul:int->int->int)
               ((int_add:int->int->int) (b:int) (a:int))
              (y:int))))
    ==> (?(d:int).
             (int_divides:int->int->bool) (d:int) (a:int) /\
             (int_divides:int->int->bool) (d:int) (b:int) /\
             (?(x:int) (y:int).
                  (d:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [21]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),4,20;
    (int_lt:int->int->bool)
    ((int_add:int->int->int)
     ((int_abs:int->int) ((int_sub:int->int->int) (a:int) (b:int)))
    ((int_abs:int->int) (b:int)))
    ((int_add:int->int->int) ((int_abs:int->int) (a:int))
    ((int_abs:int->int) (b:int))) \/
    (int_lt:int->int->bool)
    ((int_add:int->int->int)
     ((int_abs:int->int) ((int_add:int->int->int) (a:int) (b:int)))
    ((int_abs:int->int) (b:int)))
    ((int_add:int->int->int) ((int_abs:int->int) (a:int))
    ((int_abs:int->int) (b:int))) \/
    (int_lt:int->int->bool)
    ((int_add:int->int->int) ((int_abs:int->int) (a:int))
    ((int_abs:int->int) ((int_sub:int->int->int) (b:int) (a:int))))
    ((int_add:int->int->int) ((int_abs:int->int) (a:int))
    ((int_abs:int->int) (b:int))) \/
    (int_lt:int->int->bool)
    ((int_add:int->int->int) ((int_abs:int->int) (a:int))
    ((int_abs:int->int) ((int_add:int->int->int) (b:int) (a:int))))
    ((int_add:int->int->int) ((int_abs:int->int) (a:int))
    ((int_abs:int->int) (b:int)))
    ==> (?(d:int).
             (int_divides:int->int->bool) (d:int) (a:int) /\
             (int_divides:int->int->bool) (d:int) (b:int) /\
             (?(x:int) (y:int).
                  (d:int) =
                  (int_add:int->int->int)
                  ((int_mul:int->int->int) (a:int) (x:int))
                  ((int_mul:int->int->int) (b:int) (y:int)))) [22]
      by MIZ3_HOL_BRANCHES [""] 4 (DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN (ANTE_RES_THEN MP_TAC))),4,15,17,19,21;
    ?(d:int).
        (int_divides:int->int->bool) (d:int) (a:int) /\
        (int_divides:int->int->bool) (d:int) (b:int) /\
        (?(x:int) (y:int).
             (d:int) =
             (int_add:int->int->int)
             ((int_mul:int->int->int) (a:int) (x:int))
             ((int_mul:int->int->int) (b:int) (y:int))) [23]
      by MIZ3_HOL_BRANCHES [""] 2 (exec_tactic "let INT_GCD_EXISTS_CASES =\n  INT_ARITH\n    (parse_term\n       \"((a:int) = (int_of_num:num->int)0 \\\\/ (b:int) = (int_of_num:num->int)0) \\\\/\\n(int_lt:int->int->bool)\\n((int_add:int->int->int)\\n ((int_abs:int->int) ((int_sub:int->int->int) (a:int) (b:int)))\\n((int_abs:int->int) (b:int)))\\n((int_add:int->int->int) ((int_abs:int->int) (a:int))\\n((int_abs:int->int) (b:int))) \\\\/\\n(int_lt:int->int->bool)\\n((int_add:int->int->int)\\n ((int_abs:int->int) ((int_add:int->int->int) (a:int) (b:int)))\\n((int_abs:int->int) (b:int)))\\n((int_add:int->int->int) ((int_abs:int->int) (a:int))\\n((int_abs:int->int) (b:int))) \\\\/\\n(int_lt:int->int->bool)\\n((int_add:int->int->int) ((int_abs:int->int) (a:int))\\n((int_abs:int->int) ((int_sub:int->int->int) (b:int) (a:int))))\\n((int_add:int->int->int) ((int_abs:int->int) (a:int))\\n((int_abs:int->int) (b:int))) \\\\/\\n(int_lt:int->int->bool)\\n((int_add:int->int->int) ((int_abs:int->int) (a:int))\\n((int_abs:int->int) ((int_add:int->int->int) (b:int) (a:int))))\\n((int_add:int->int->int) ((int_abs:int->int) (a:int))\\n((int_abs:int->int) (b:int)))\") in\nDISJ_CASES_THEN MP_TAC INT_GCD_EXISTS_CASES"),4,13,22;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),4,23;
  (!(a:int) (b:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0)
       ((int_add:int->int->int) ((int_abs:int->int) (a:int))
       ((int_abs:int->int) (b:int)))) /\
  (!(a:int) (b:int).
       (!(x':int) (y':int).
            (int_lt:int->int->bool)
            ((int_add:int->int->int) ((int_abs:int->int) (x':int))
            ((int_abs:int->int) (y':int)))
            ((int_add:int->int->int) ((int_abs:int->int) (a:int))
            ((int_abs:int->int) (b:int)))
            ==> (?(d:int).
                     (int_divides:int->int->bool) (d:int) (x':int) /\
                     (int_divides:int->int->bool) (d:int) (y':int) /\
                     (?(x:int) (y:int).
                          (d:int) =
                          (int_add:int->int->int)
                          ((int_mul:int->int->int) (x':int) (x:int))
                          ((int_mul:int->int->int) (y':int) (y:int)))))
       ==> (?(d:int).
                (int_divides:int->int->bool) (d:int) (a:int) /\
                (int_divides:int->int->bool) (d:int) (b:int) /\
                (?(x:int) (y:int).
                     (d:int) =
                     (int_add:int->int->int)
                     ((int_mul:int->int->int) (a:int) (x:int))
                     ((int_mul:int->int->int) (b:int) (y:int))))) [24]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,3;
  (!(a:int) (b:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0)
       ((\(x:int) (y:int).
             (int_add:int->int->int) ((int_abs:int->int) (x:int))
             ((int_abs:int->int) (y:int)))
        (a:int)
       (b:int))) /\
  (!(a:int) (b:int).
       (!(x':int) (y':int).
            (int_lt:int->int->bool)
            ((\(x:int) (y:int).
                  (int_add:int->int->int) ((int_abs:int->int) (x:int))
                  ((int_abs:int->int) (y:int)))
             (x':int)
            (y':int))
            ((\(x:int) (y:int).
                  (int_add:int->int->int) ((int_abs:int->int) (x:int))
                  ((int_abs:int->int) (y:int)))
             (a:int)
            (b:int))
            ==> (?(d:int).
                     (int_divides:int->int->bool) (d:int) (x':int) /\
                     (int_divides:int->int->bool) (d:int) (y':int) /\
                     (?(x:int) (y:int).
                          (d:int) =
                          (int_add:int->int->int)
                          ((int_mul:int->int->int) (x':int) (x:int))
                          ((int_mul:int->int->int) (y':int) (y:int)))))
       ==> (?(d:int).
                (int_divides:int->int->bool) (d:int) (a:int) /\
                (int_divides:int->int->bool) (d:int) (b:int) /\
                (?(x:int) (y:int).
                     (d:int) =
                     (int_add:int->int->int)
                     ((int_mul:int->int->int) (a:int) (x:int))
                     ((int_mul:int->int->int) (b:int) (y:int))))) [25]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),24;
  ?(m:int->int->int).
      (!(a:int) (b:int).
           (int_le:int->int->bool) ((int_of_num:num->int)0)
           ((m:int->int->int) (a:int) (b:int))) /\
      (!(a:int) (b:int).
           (!(x':int) (y':int).
                (int_lt:int->int->bool)
                ((m:int->int->int) (x':int) (y':int))
                ((m:int->int->int) (a:int) (b:int))
                ==> (?(d:int).
                         (int_divides:int->int->bool) (d:int) (x':int) /\
                         (int_divides:int->int->bool) (d:int) (y':int) /\
                         (?(x:int) (y:int).
                              (d:int) =
                              (int_add:int->int->int)
                              ((int_mul:int->int->int) (x':int)
                              (x:int))
                              ((int_mul:int->int->int) (y':int)
                              (y:int)))))
           ==> (?(d:int).
                    (int_divides:int->int->bool) (d:int) (a:int) /\
                    (int_divides:int->int->bool) (d:int) (b:int) /\
                    (?(x:int) (y:int).
                         (d:int) =
                         (int_add:int->int->int)
                         ((int_mul:int->int->int) (a:int) (x:int))
                         ((int_mul:int->int->int) (b:int) (y:int))))) [26]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term
     "\\(x:int) (y:int).\n    (int_add:int->int->int) ((int_abs:int->int) (x:int))\n    ((int_abs:int->int) (y:int))")),25;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC WF_INT_MEASURE_2),26;
|miz}));;

let INT_GCD_EXISTS_POS = Miz3_inline.prove
 (`!a b. ?d. &0 <= d /\ d divides a /\ d divides b /\ ?x y. d = a * x + b * y`,
  ("@binding:int.ml:1960:4:INT_GCD_EXISTS_POS:0", {miz|!a b. (exists d.
    &0 <= d /\
    d divides a /\
    d divides b /\
    (exists x y. d = a * x + b * y))
proof
  let a b be int;
  now [sufficient]
    let d be int;
    assume d divides a /\ d divides b /\ (exists x y. d = a * x + b * y) [hyp];
    thus exists d.
        &0 <= d /\
        d divides a /\
        d divides b /\
        (exists x y. d = a * x + b * y)
    proof
      now [first]
        assume &0 <= d [hyp2];
        thus exists d.
            &0 <= d /\
            d divides a /\
            d divides b /\
            (exists x y. d = a * x + b * y) by ASM_MESON_TAC
          [INTEGER_RULE `(--d) divides x <=> d divides x`;
          INT_ARITH
            `(int_add:int->int->int)
        ((int_mul:int->int->int) (a:int) ((int_neg:int->int) (x:int)))
        ((int_mul:int->int->int) (b:int) ((int_neg:int->int) (y:int))) =
        (int_neg:int->int)
        ((int_add:int->int->int) ((int_mul:int->int->int) (a:int) (x:int))
        ((int_mul:int->int->int) (b:int) (y:int)))`], hyp, hyp2;
      end;
      now [second]
        assume &0 <= --d [hyp3];
        thus exists d.
            &0 <= d /\
            d divides a /\
            d divides b /\
            (exists x y. d = a * x + b * y) by ASM_MESON_TAC
          [INTEGER_RULE `(--d) divides x <=> d divides x`;
          INT_ARITH
            `(int_add:int->int->int)
        ((int_mul:int->int->int) (a:int) ((int_neg:int->int) (x:int)))
        ((int_mul:int->int->int) (b:int) ((int_neg:int->int) (y:int))) =
        (int_neg:int->int)
        ((int_add:int->int->int) ((int_mul:int->int->int) (a:int) (x:int))
        ((int_mul:int->int->int) (b:int) (y:int)))`], hyp, hyp3;
      end;
    qed by DISJ_CASES_TAC (SPEC `d:int` INT_LE_NEGTOTAL), hyp, first, second;
  end;
qed by X_CHOOSE_TAC `d:int`
  (SPECL [`a:int`; `b:int`] INT_GCD_EXISTS), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence define (positive) integer gcd and lcm operations, with a few        *)
(* basic properties of the latter; most analogous gcd ones get automated.    *)
(* ------------------------------------------------------------------------- *)

overload_interface("gcd",`int_gcd:int#int->int`);;
overload_interface("lcm",`int_lcm:int#int->int`);;

let int_gcd = new_specification ["int_gcd"]
 (REWRITE_RULE[EXISTS_UNCURRY; SKOLEM_THM] INT_GCD_EXISTS_POS);;

let int_lcm = new_definition
 `int_lcm(m,n) = if m * n = &0 then &0 else abs(m * n) div gcd(m,n)`;;

let INT_DIVIDES_LABS = Miz3_inline.prove
 (`!d n. abs(d) divides n <=> d divides n`,
  ("@binding:int.ml:1982:4:INT_DIVIDES_LABS:0", {miz|forall d n. abs d divides n <=> d divides n
proof
  let d n be int;
  (if &0 <= d then d else --d) divides n <=> d divides n [sufficient]
  proof
    cases;
    suppose &0 <= d [case_hyp];
    qed by REWRITE_TAC, case_hyp;
    suppose ~(&0 <= d) [case_hyp2];
      --d divides n <=> d divides n [reduced] by INTEGER_TAC, case_hyp2;
    qed by REWRITE_TAC, case_hyp2, reduced;
  end;
qed by SIMP_TAC [INT_ABS], sufficient;
|miz}));;

let INT_DIVIDES_RABS = Miz3_inline.prove
 (`!d n. d divides (abs n) <=> d divides n`,
  ("@binding:int.ml:1986:4:INT_DIVIDES_RABS:0", {miz|forall d n. d divides abs n <=> d divides n
proof
  let d n be int;
  d divides (if &0 <= n then n else --n) <=> d divides n [sufficient]
  proof
    cases;
    suppose &0 <= n [case_hyp];
    qed by REWRITE_TAC, case_hyp;
    suppose ~(&0 <= n) [case_hyp2];
      d divides --n <=> d divides n [reduced] by INTEGER_TAC, case_hyp2;
    qed by REWRITE_TAC, case_hyp2, reduced;
  end;
qed by SIMP_TAC [INT_ABS], sufficient;
|miz}));;

let INT_DIVIDES_ABS = Miz3_inline.prove
 (`(!d n. abs(d) divides n <=> d divides n) /\
   (!d n. d divides (abs n) <=> d divides n)`,
  ("@binding:int.ml:1990:4:INT_DIVIDES_ABS:0", {miz|(forall d n. abs d divides n <=> d divides n) /\
(forall d n. d divides abs n <=> d divides n) by REWRITE_TAC [INT_DIVIDES_LABS; INT_DIVIDES_RABS];
|miz}));;

let INT_LCM_POS = Miz3_inline.prove
 (`!m n. &0 <= lcm(m,n)`,
  ("@binding:int.ml:1995:4:INT_LCM_POS:0", {miz|forall m n. &0 <= lcm (m,n)
proof
  let m n be int;
  &0 <= (if m * n = &0 then &0 else abs (m * n) div gcd (m,n)) [sufficient]
  proof
    cases;
    suppose m * n = &0 [case_hyp];
    qed by ASM_SIMP_TAC [INT_POS; INT_ABS_POS; INT_LE_DIV; int_gcd], case_hyp;
    suppose ~(m * n = &0) [case_hyp2];
    qed by ASM_SIMP_TAC [INT_POS; INT_ABS_POS; INT_LE_DIV; int_gcd], case_hyp2;
  end;
qed by REWRITE_TAC [int_lcm], sufficient;
|miz}));;

let INT_MUL_GCD_LCM = Miz3_inline.prove
 (`!m n:int. gcd(m,n) * lcm(m,n) = abs(m * n)`,
  ("@binding:int.ml:2000:4:INT_MUL_GCD_LCM:0", {miz|forall m n. gcd (m,n) * lcm (m,n) = abs (m * n)
proof
  let m n be int;
  gcd (m,n) * (if m * n = &0 then &0 else abs (m * n) div gcd (m,n)) =
  abs (m * n) [sufficient]
  proof
    cases;
    suppose m * n = &0 [case_hyp];
    qed by ASM_REWRITE_TAC [INT_MUL_RZERO; INT_ABS_NUM], case_hyp;
    suppose ~(m * n = &0) [case_hyp2];
      gcd (m,n) divides (if &0 <= m * n then m * n else --(m * n)) [sufficient3] by ASM_MESON_TAC
        [int_gcd;
        INTEGER_RULE
          `d divides m ==> d divides (m * n:int) /\ d divides --(m * n)`], case_hyp2;
      gcd (m,n) divides abs (m * n) [sufficient2] by REWRITE_TAC [INT_ABS], sufficient3;
      gcd (m,n) * abs (m * n) div gcd (m,n) = abs (m * n) [reduced] by REWRITE_TAC [INT_MUL_DIV_EQ], sufficient2;
    qed by REWRITE_TAC, case_hyp2, reduced;
  end;
qed by REWRITE_TAC [int_lcm], sufficient;
|miz}));;

let INT_MUL_LCM_GCD = Miz3_inline.prove
 (`!m n:int. lcm(m,n) * gcd(m,n) = abs(m * n)`,
  ("@binding:int.ml:2008:4:INT_MUL_LCM_GCD:0", {miz|forall m n. lcm (m,n) * gcd (m,n) = abs (m * n) by MESON_TAC [INT_MUL_SYM; INT_MUL_GCD_LCM];
|miz}));;

let INT_DIVIDES_LCM_GCD = Miz3_inline.prove
 (`!m n d:int. d divides lcm(m,n) <=> d * gcd(m,n) divides m * n`,
  ("@binding:int.ml:2012:4:INT_DIVIDES_LCM_GCD:0", {miz|!(m:int) (n:int) (d:int).
    (int_divides:int->int->bool) (d:int)
    ((int_lcm:int#int->int) ((m:int),(n:int))) =
    (int_divides:int->int->bool)
    ((int_mul:int->int->int) (d:int)
    ((int_gcd:int#int->int) ((m:int),(n:int))))
    ((int_mul:int->int->int) (m:int) (n:int)) [1]
proof
  !(d:int) (m:int) (n:int).
      (int_divides:int->int->bool) (d:int)
      ((int_lcm:int#int->int) ((m:int),(n:int))) =
      (int_divides:int->int->bool)
      ((int_mul:int->int->int) (d:int)
      ((int_gcd:int#int->int) ((m:int),(n:int))))
      ((int_mul:int->int->int) (m:int) (n:int)) [2]
  proof
    let d m n be int;
    (int_mul:int->int->int) (m:int) (n:int) = (int_of_num:num->int)0
    ==> (int_divides:int->int->bool) (d:int) ((int_of_num:num->int)0) =
        (int_divides:int->int->bool)
        ((int_mul:int->int->int) (d:int)
        ((int_gcd:int#int->int) ((m:int),(n:int))))
        ((int_mul:int->int->int) (m:int) (n:int)) [3]
    proof
      assume (int_mul:int->int->int) (m:int) (n:int) =
             (int_of_num:num->int)0 [4];
      (int_divides:int->int->bool) (d:int) ((int_of_num:num->int)0) =
      (int_divides:int->int->bool)
      ((int_mul:int->int->int) (d:int)
      ((int_gcd:int#int->int) ((m:int),(n:int))))
      ((int_of_num:num->int)0) [5]
        by MIZ3_HOL_CONTEXT [""] (INTEGER_TAC),4;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,5;
    ~((int_mul:int->int->int) (m:int) (n:int) = (int_of_num:num->int)0)
    ==> (int_divides:int->int->bool) (d:int)
        ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
         (int_gcd:int#int->int) ((m:int),(n:int))) =
        (int_divides:int->int->bool)
        ((int_mul:int->int->int) (d:int)
        ((int_gcd:int#int->int) ((m:int),(n:int))))
        ((int_mul:int->int->int) (m:int) (n:int)) [6]
    proof
      assume ~((int_mul:int->int->int) (m:int) (n:int) =
               (int_of_num:num->int)0) [7];
      (int_divides:int->int->bool)
      ((int_gcd:int#int->int) ((m:int),(n:int)))
      ((int_mul:int->int->int) (m:int) (n:int)) [8] by MIZ3_HOL_CONTEXT [""] (MESON_TAC
  [int_gcd;
  INTEGER_RULE (parse_term "d divides m ==> d divides (m * n:int)")]),7;
      (int_divides:int->int->bool)
      ((int_mul:int->int->int)
       ((int_gcd:int#int->int) ((m:int),(n:int)))
      (d:int))
      ((int_mul:int->int->int) (m:int) (n:int)) =
      (int_divides:int->int->bool)
      ((int_mul:int->int->int) (d:int)
      ((int_gcd:int#int->int) ((m:int),(n:int))))
      ((int_mul:int->int->int) (m:int) (n:int)) [9]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [INT_MUL_SYM]),7;
      (int_divides:int->int->bool) (d:int)
      ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
       (int_gcd:int#int->int) ((m:int),(n:int))) =
      (int_divides:int->int->bool)
      ((int_mul:int->int->int)
       ((int_gcd:int#int->int) ((m:int),(n:int)))
      (d:int))
      ((int_mul:int->int->int) (m:int) (n:int))
      ==> (int_divides:int->int->bool) (d:int)
          ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
           (int_gcd:int#int->int) ((m:int),(n:int))) =
          (int_divides:int->int->bool)
          ((int_mul:int->int->int) (d:int)
          ((int_gcd:int#int->int) ((m:int),(n:int))))
          ((int_mul:int->int->int) (m:int) (n:int)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),7,9;
      ((int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((m:int),(n:int)))
       ((int_mul:int->int->int) (m:int) (n:int))
       ==> (int_divides:int->int->bool) (d:int)
           ((int_abs:int->int)
            ((int_mul:int->int->int) (m:int) (n:int)) div
            (int_gcd:int#int->int) ((m:int),(n:int))) =
           (int_divides:int->int->bool)
           ((int_mul:int->int->int)
            ((int_gcd:int#int->int) ((m:int),(n:int)))
           (d:int))
           ((int_mul:int->int->int) (m:int) (n:int)))
      ==> (int_divides:int->int->bool) (d:int)
          ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
           (int_gcd:int#int->int) ((m:int),(n:int))) =
          (int_divides:int->int->bool)
          ((int_mul:int->int->int) (d:int)
          ((int_gcd:int#int->int) ((m:int),(n:int))))
          ((int_mul:int->int->int) (m:int) (n:int)) [11]
        by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),7,8,10;
      ((int_divides:int->int->bool)
       ((int_gcd:int#int->int) ((m:int),(n:int)))
       ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)))
       ==> (int_divides:int->int->bool) (d:int)
           ((int_abs:int->int)
            ((int_mul:int->int->int) (m:int) (n:int)) div
            (int_gcd:int#int->int) ((m:int),(n:int))) =
           (int_divides:int->int->bool)
           ((int_mul:int->int->int)
            ((int_gcd:int#int->int) ((m:int),(n:int)))
           (d:int))
           ((int_abs:int->int)
           ((int_mul:int->int->int) (m:int) (n:int))))
      ==> (int_divides:int->int->bool) (d:int)
          ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
           (int_gcd:int#int->int) ((m:int),(n:int))) =
          (int_divides:int->int->bool)
          ((int_mul:int->int->int) (d:int)
          ((int_gcd:int#int->int) ((m:int),(n:int))))
          ((int_mul:int->int->int) (m:int) (n:int)) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_ABS_ZERO; INT_DIVIDES_ABS]),7,11;
      (int_divides:int->int->bool) (d:int)
      ((int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
       (int_gcd:int#int->int) ((m:int),(n:int))) =
      (int_divides:int->int->bool)
      ((int_mul:int->int->int) (d:int)
      ((int_gcd:int#int->int) ((m:int),(n:int))))
      ((int_mul:int->int->int) (m:int) (n:int)) [13] by MIZ3_HOL_BRANCHES [""] 1 (W
  ((o)
     ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) INT_DIVIDES_DIVIDES_DIV))
        lhand) snd)),7,12;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),7,13;
    (int_divides:int->int->bool) (d:int)
    (if (int_mul:int->int->int) (m:int) (n:int) =
        (int_of_num:num->int)0
     then (int_of_num:num->int)0
     else (int_abs:int->int) ((int_mul:int->int->int) (m:int) (n:int)) div
          (int_gcd:int#int->int) ((m:int),(n:int))) =
    (int_divides:int->int->bool)
    ((int_mul:int->int->int) (d:int)
    ((int_gcd:int#int->int) ((m:int),(n:int))))
    ((int_mul:int->int->int) (m:int) (n:int)) [14]
      by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_lcm]),14;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_LCM_DIVIDES = Miz3_inline.prove
 (`!m n d:int. lcm(m,n) divides d <=> m divides d /\ n divides d`,
  ("@binding:int.ml:2022:4:INT_LCM_DIVIDES:0", {miz|!(m:int) n d. (lcm (m,n) divides d <=> m divides d /\ n divides d)
proof
  let m n d be int;
  (if m * n = &0 then &0 else abs (m * n) div gcd (m,n)) divides d <=>
  m divides d /\ n divides d [sufficient]
  proof
    cases;
    suppose m * n = &0 [case_hyp];
      &0 divides d <=> m divides d /\ n divides d [reduced] by INTEGER_TAC, case_hyp;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(m * n = &0) [case_hyp2];
      abs (m * n) div gcd (m,n) divides d <=> m divides d /\ n divides d [reduced2]
      proof
        (gcd (m,n) divides abs (m * n) /\ (abs (m * n) = &0 ==> d = &0)
         ==> (abs (m * n) div gcd (m,n) divides d <=>
              abs (m * n) divides gcd (m,n) * d))
        ==> (abs (m * n) div gcd (m,n) divides d <=>
             m divides d /\ n divides d) [sufficient2]
        proof
          (gcd (m,n) divides m * n
           ==> (abs (m * n) div gcd (m,n) divides d <=>
                m * n divides gcd (m,n) * d))
          ==> (abs (m * n) div gcd (m,n) divides d <=>
               m divides d /\ n divides d) [sufficient3]
          proof
            gcd (m,n) divides m * n [first] by MESON_TAC
              [int_gcd;
              INTEGER_RULE `d divides m ==> d divides (m * n:int)`], case_hyp2;
            (abs (m * n) div gcd (m,n) divides d <=> m * n divides gcd (m,n) * d)
            ==> (abs (m * n) div gcd (m,n) divides d <=>
                 m divides d /\ n divides d) [second]
            proof
              m * n divides gcd (m,n) * d <=> m divides d /\ n divides d [sufficient4] by (MP_TAC (SPECL [`m:int`; `n:int`] int_gcd) THEN INTEGER_TAC), case_hyp2;
            qed by DISCH_THEN SUBST1_TAC, case_hyp2, sufficient4;
          qed by ANTS_TAC, case_hyp2, first, second;
        qed by ASM_REWRITE_TAC [INT_ABS_ZERO; INT_DIVIDES_ABS], case_hyp2, sufficient3;
      qed by W
        ((o)
           ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) INT_DIVIDES_DIV_DIVIDES))
              lhand) snd), case_hyp2, sufficient2;
    qed by REWRITE_TAC, case_hyp2, reduced2;
  end;
qed by REWRITE_TAC [int_lcm], sufficient;
|miz}));;

let INT_LCM = Miz3_inline.prove
 (`!m n. m divides lcm(m,n) /\
         n divides lcm(m,n) /\
         (!d. m divides d /\ n divides d ==> lcm(m,n) divides d)`,
  ("@binding:int.ml:2033:4:INT_LCM:0", {miz|!(m:int) n. (m divides lcm (m,n) /\
n divides lcm (m,n) /\
(forall d. m divides d /\ n divides d ==> lcm (m,n) divides d))
proof
  (((!) :(int->bool)->bool)
   (\(m :int).
    (((!) :(int->bool)->bool)
     (\(n :int).
      ((((/\) :bool->bool->bool)
        (((int_divides :int->int->bool)
          (((int_mul :int->int->int) (m :int))
           ((int_gcd :int#int->int)
            ((((,) :int->int->int#int) (m :int)) (n :int)))))
         (((int_mul :int->int->int) (m :int)) (n :int))))
       (((int_divides :int->int->bool)
         (((int_mul :int->int->int) (n :int))
          ((int_gcd :int#int->int)
           ((((,) :int->int->int#int) (m :int)) (n :int)))))
        (((int_mul :int->int->int) (m :int)) (n :int)))))))) [sufficient]
  proof
    let m n be int;
  qed by (MP_TAC (SPECL [`m:int`; `n:int`] int_gcd) THEN INTEGER_TAC);
qed by REWRITE_TAC [INT_LCM_DIVIDES; INT_DIVIDES_LCM_GCD], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Add their elimination to INTEGER_TAC (better for gcd at the moment).      *)
(* ------------------------------------------------------------------------- *)

let INTEGER_TAC =
  let GCD_ELIM_TAC =
    let gcd_tm = `gcd:int#int->int` in
    let dest_gcd tm =
      let l,r = dest_comb tm in
      if l = gcd_tm then dest_pair r else failwith "dest_gcd" in
    REPEAT GEN_TAC THEN
    W(fun (asl,w) ->
          let gts = find_terms (can dest_gcd) w in
          let ths = map
           (fun tm -> let a,b = dest_gcd tm in SPECL [a;b] int_gcd) gts in
          MAP_EVERY MP_TAC ths THEN
          MAP_EVERY SPEC_TAC (zip gts (map (genvar o type_of) gts))) in
  let pth = prove
   (`!d a b:int. d divides gcd(a,b) <=> d divides a /\ d divides b`,
    GCD_ELIM_TAC THEN INTEGER_TAC) in
  GEN_REWRITE_TAC TOP_DEPTH_CONV
   [pth; INT_DIVIDES_ABS; INT_DIVIDES_LCM_GCD; INT_LCM_DIVIDES] THEN
  REPEAT(GEN_TAC ORELSE CONJ_TAC) THEN GCD_ELIM_TAC THEN INTEGER_TAC;;

let INTEGER_RULE tm = prove(tm,INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Mapping from nonnegative integers back to natural numbers.                *)
(* ------------------------------------------------------------------------- *)

let num_of_int = new_definition
  `num_of_int x = @n. &n = x`;;

let NUM_OF_INT_OF_NUM = Miz3_inline.prove
 (`!n. num_of_int(&n) = n`,
  ("@binding:int.ml:2074:4:NUM_OF_INT_OF_NUM:0", {miz|forall n. num_of_int (&n) = n by REWRITE_TAC [num_of_int; INT_OF_NUM_EQ; SELECT_UNIQUE];
|miz}));;

let INT_OF_NUM_OF_INT = Miz3_inline.prove
 (`!x. &0 <= x ==> &(num_of_int x) = x`,
  ("@binding:int.ml:2078:4:INT_OF_NUM_OF_INT:0", {miz|forall x. &0 <= x ==> &(num_of_int x) = x
proof
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((=) :int->int->bool)
      ((int_of_num :num->int)
       (((@) :(num->bool)->num)
        (\(n' :num).
         ((((=) :int->int->bool) ((int_of_num :num->int) (n' :num)))
          ((int_of_num :num->int) (n :num)))))))
     ((int_of_num :num->int) (n :num))))) [sufficient]
  proof
    let n be num;
  qed by (CONV_TAC SELECT_CONV THEN MESON_TAC []);
qed by REWRITE_TAC [GSYM INT_FORALL_POS; num_of_int], sufficient;
|miz}));;

let NUM_OF_INT = Miz3_inline.prove
 (`!x. &0 <= x <=> (&(num_of_int x) = x)`,
  ("@binding:int.ml:2083:4:NUM_OF_INT:0", {miz|forall x. &0 <= x <=> &(num_of_int x) = x by MESON_TAC [INT_OF_NUM_OF_INT; INT_POS];
|miz}));;

let NUM_OF_INT_ADD = Miz3_inline.prove
 (`!x y. &0 <= x /\ &0 <= y
         ==> num_of_int(x + y) = num_of_int x + num_of_int y`,
  ("@binding:int.ml:2087:4:NUM_OF_INT_ADD:0", {miz|!x y. (&0 <= x /\ &0 <= y ==> num_of_int (x + y) = num_of_int x + num_of_int y) by REWRITE_TAC [RIGHT_FORALL_IMP_THM; IMP_CONJ; GSYM INT_FORALL_POS; INT_OF_NUM_ADD; NUM_OF_INT_OF_NUM];
|miz}));;

let NUM_OF_INT_MUL = Miz3_inline.prove
 (`!x y. &0 <= x /\ &0 <= y
         ==> num_of_int(x * y) = num_of_int x * num_of_int y`,
  ("@binding:int.ml:2093:4:NUM_OF_INT_MUL:0", {miz|!x y. (&0 <= x /\ &0 <= y ==> num_of_int (x * y) = num_of_int x * num_of_int y) by REWRITE_TAC [RIGHT_FORALL_IMP_THM; IMP_CONJ; GSYM INT_FORALL_POS; INT_OF_NUM_MUL; NUM_OF_INT_OF_NUM];
|miz}));;

let NUM_OF_INT_POW = Miz3_inline.prove
 (`!x n. &0 <= x ==> num_of_int(x pow n) = num_of_int x EXP n`,
  ("@binding:int.ml:2099:4:NUM_OF_INT_POW:0", {miz|forall x n. &0 <= x ==> num_of_int (x pow n) = num_of_int x EXP n by (GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN REWRITE_TAC [GSYM INT_FORALL_POS; INT_OF_NUM_POW; NUM_OF_INT_OF_NUM]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now define similar notions over the natural numbers.                      *)
(* ------------------------------------------------------------------------- *)

overload_interface("divides",`num_divides:num->num->bool`);;
overload_interface ("mod",`num_mod:num->num->num->bool`);;
overload_interface("coprime",`num_coprime:num#num->bool`);;
overload_interface("gcd",`num_gcd:num#num->num`);;
overload_interface("lcm",`num_lcm:num#num->num`);;

let num_divides = new_definition
 `a divides b <=> &a divides &b`;;

let num_mod = new_definition
  `(mod n) x y <=> (mod &n) (&x) (&y)`;;

let num_congruent = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) <=> (&x == &y) (mod &n)`,
  ("@binding:int.ml:2120:4:num_congruent:0", {miz|!x y n. (((((=) :bool->bool->bool)
  (((((==) :num->num->(num->num->bool)->bool) (x :num)) (y :num))
   ((num_mod :num->num->num->bool) (n :num))))
 (((((==) :int->int->(int->int->bool)->bool)
    ((int_of_num :num->int) (x :num)))
   ((int_of_num :num->int) (y :num)))
  ((int_mod :int->int->int->bool) ((int_of_num :num->int) (n :num)))))) by REWRITE_TAC [cong; num_mod];
|miz}));;

let num_coprime = new_definition
 `coprime(a,b) <=> coprime(&a,&b)`;;

let num_gcd = new_definition
 `gcd(a,b) = num_of_int(gcd(&a,&b))`;;

let num_lcm = new_definition
 `lcm(a,b) = num_of_int(lcm(&a,&b))`;;

(* ------------------------------------------------------------------------- *)
(* Map an assertion over N to an integer equivalent.                         *)
(* To make this work nicely, all variables of type num should be quantified. *)
(* ------------------------------------------------------------------------- *)

let NUM_TO_INT_CONV =
  let pth_relativize = Miz3_inline.prove
   (`((!n. P(&n)) <=> (!i. ~(&0 <= i) \/ P i)) /\
     ((?n. P(&n)) <=> (?i. &0 <= i /\ P i))`,
    ("@binding:int.ml:2139:23:__miz3_local_92863:0", {miz|parameter P be int->bool;
(!(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
(!(i:int).
     ~(int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) \/
     (P:int->bool) (i:int)) /\
(?(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
(?(i:int).
     (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
     (P:int->bool) (i:int)) [1]
proof
  (!(i:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int)
       ==> (P:int->bool) (i:int)) =
  (!(i:int).
       ~(int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) \/
       (P:int->bool) (i:int)) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_EXISTS_POS; INT_FORALL_POS]),2;
|miz})) in
  let relation_conv = (GEN_REWRITE_CONV TOP_SWEEP_CONV o map GSYM)
   [INT_OF_NUM_EQ; INT_OF_NUM_LE; INT_OF_NUM_LT; INT_OF_NUM_GE; INT_OF_NUM_GT;
    INT_OF_NUM_SUC; INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_OF_NUM_POW]
  and quantifier_conv = GEN_REWRITE_CONV DEPTH_CONV [pth_relativize] in
  NUM_SIMPLIFY_CONV THENC relation_conv THENC quantifier_conv;;

(* ------------------------------------------------------------------------- *)
(* Linear decision procedure for the naturals at last!                       *)
(* ------------------------------------------------------------------------- *)

let ARITH_RULE =
  let init_conv =
    NUM_SIMPLIFY_CONV THENC
    GEN_REWRITE_CONV DEPTH_CONV [ADD1] THENC
    PROP_ATOM_CONV (BINOP_CONV NUM_NORMALIZE_CONV) THENC
    PRENEX_CONV THENC
    (GEN_REWRITE_CONV TOP_SWEEP_CONV o map GSYM)
      [INT_OF_NUM_EQ; INT_OF_NUM_LE; INT_OF_NUM_LT; INT_OF_NUM_GE;
       INT_OF_NUM_GT; INT_OF_NUM_ADD; SPEC `NUMERAL k` INT_OF_NUM_MUL;
       INT_OF_NUM_MAX; INT_OF_NUM_MIN]
  and is_numimage t =
    match t with
      Comb(Const("int_of_num",_),n) when not(is_numeral n) -> true
    | _ -> false in
  fun tm ->
    try
      let th1 = init_conv tm in
      let tm1 = rand(concl th1) in
      let avs,bod = strip_forall tm1 in
      let nim = setify(find_terms is_numimage bod) in
      let gvs = map (genvar o type_of) nim in
      let pths = map (fun v -> SPEC (rand v) INT_POS) nim in
      let ibod = itlist (curry mk_imp o concl) pths bod in
      let gbod = subst (zip gvs nim) ibod in
      let th2 = INST (zip nim gvs) (INT_ARITH gbod) in
      let th3 = GENL avs (rev_itlist (C MP) pths th2) in
      EQ_MP (SYM th1) th3
    with Failure msg ->
      failwith ("ARITH_RULE `" ^ (string_of_term tm) ^ "`: " ^ msg);;

let ARITH_TAC = CONV_TAC(EQT_INTRO o ARITH_RULE);;

let ASM_ARITH_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (not o is_forall o concl))) THEN
  ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* Enhanced integer procedures eliminating div and rem (replacing first one) *)
(* ------------------------------------------------------------------------- *)

let INT_ARITH =
  let atom_CONV =
    let pth = Miz3_inline.prove
      (`(~(x:int <= y) <=> y + &1 <= x) /\
        (~(x < y) <=> y <= x) /\
        (~(x = y) <=> x + &1 <= y \/ y + &1 <= x) /\
        (x < y <=> x + &1 <= y)`,
       ("@binding:int.ml:2195:14:__miz3_local_95237:0", {miz|parameter x y be int;
(~(x <= y) <=> y + &1 <= x) /\
(~(x < y) <=> y <= x) /\
(~(x = y) <=> x + &1 <= y \/ y + &1 <= x) /\
(x < y <=> x + &1 <= y) by REWRITE_TAC [INT_NOT_LE; INT_NOT_LT; INT_NOT_EQ; INT_LT_DISCRETE];
|miz})) in
    GEN_REWRITE_CONV I [pth]
  and bub_CONV = GEN_REWRITE_CONV TOP_SWEEP_CONV
   [int_eq; int_le; int_lt; int_ge; int_gt;
    int_of_num_th; int_neg_th; int_add_th; int_mul_th;
    int_sub_th; int_pow_th; int_abs_th; int_max_th; int_min_th] in
  let base_CONV = TRY_CONV atom_CONV THENC bub_CONV in
  let NNF_NORM_CONV = GEN_NNF_CONV false
   (base_CONV,fun t -> base_CONV t,base_CONV(mk_neg t)) in
  let INT_POS_RULE =
    let x_tm = `x:int` and y_tm = `y:int` and n_tm = `n:num` in
    let pth_pos = SPEC n_tm INT_POS
    and pth_add = SPECL [x_tm;y_tm] INT_LE_ADD
    and pth_mul = SPECL [x_tm;y_tm] INT_LE_MUL
    and pth_pow = SPECL [x_tm;n_tm] INT_POW_LE in
    let rec rule tm =
      match tm with
        Comb(Const("int_of_num",_),rtm) -> INST[rtm,n_tm] pth_pos
      | Comb(Comb(Const("int_add",_),ltm),rtm) ->
            let lth = rule ltm and rth = rule rtm in
            MP (INST [ltm,x_tm; rtm,y_tm] pth_add) (CONJ lth rth)
      | Comb(Comb(Const("int_mul",_),ltm),rtm) ->
            let lth = rule ltm and rth = rule rtm in
            MP (INST [ltm,x_tm; rtm,y_tm] pth_mul) (CONJ lth rth)
      | Comb(Comb(Const("int_pow",_),ltm),rtm) ->
            let lth = rule ltm in
            MP (INST [ltm,x_tm; rtm,n_tm] pth_pow) lth
      | _ -> failwith "INT_POS_RULE" in
    rule in
  let INT_DIVREM_ELIM_CONV =
    let tac =
      REWRITE_TAC[GSYM INT_LT_DISCRETE] THEN
      ASM_CASES_TAC `n:int = &0` THEN ASM_REWRITE_TAC[] THENL
       [ASM_REWRITE_TAC[INT_ABS_NUM; INT_LET_ANTISYM] THEN
        REWRITE_TAC[UNWIND_THM2; GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM] THEN
        REWRITE_TAC[INT_DIV_0; INT_REM_0];
        EQ_TAC THEN STRIP_TAC THENL
         [MAP_EVERY EXISTS_TAC [`m div n`; `m rem n`] THEN
          ASM_SIMP_TAC[INT_DIVISION; INT_LE_DIV];
          ASM_METIS_TAC[INT_DIVMOD_UNIQ]]] in
    let DIVREM_ELIM_THM = prove
     (`P (m div n) (m rem n) <=>
       ?q r. (n = &0 /\ q = &0 /\ r = m \/
              m = q * n + r /\
              &0 <= r /\ r + &1 <= abs n) /\
             P q r`,
      tac)
    and DIVREM_ELIM_THM' = prove
     (`P (m div n) (m rem n) <=>
       ?q r. (n = &0 /\ q = &0 /\ r = m \/
              m = q * n + r /\
              (&0 <= m /\ &0 <= n ==> &0 <= q) /\
              &0 <= r /\ r + &1 <= abs n) /\
             P q r`,
      tac) in
    let DIVREM_ELIM_THM_POS = prove
     (`&0 <= m /\ &0 <= n
       ==> (P (m div n) (m rem n) <=>
            ?q r. (n = &0 /\ q = &0 /\ r = m \/
                   m = q * n + r /\
                   &0 <= q /\
                   &0 <= r /\ r + &1 <= n) /\
                  P q r)`,
      SIMP_TAC[DIVREM_ELIM_THM'; INT_ABS])
    and BETA2_CONV = RATOR_CONV BETA_CONV THENC BETA_CONV
    and div_tm = `(div):int->int->int`
    and rem_tm = `(rem):int->int->int`
    and p_tm = `P:int->int->bool`
    and m_tm = `m:int`
    and n_tm = `n:int` in
    let is_divrem =
      let is_div = is_binop div_tm and is_rem = is_binop rem_tm in
      fun tm -> is_div tm || is_rem tm in
    let rec conv tm =
      try let t = hd(sort free_in
           (find_terms (fun t -> is_divrem t && free_in t tm) tm)) in
          let x = lhand t and y = rand t in
          let dtm = mk_comb(mk_comb(div_tm,x),y)
          and rtm = mk_comb(mk_comb(rem_tm,x),y) in
          let vd = genvar(type_of dtm)
          and vr = genvar(type_of rtm) in
          let p = list_mk_abs([vd;vr],subst[vd,dtm; vr,rtm] tm) in
          let th0 = INST [p,p_tm; x,m_tm; y,n_tm] DIVREM_ELIM_THM_POS in
          let th1 =
            try let ltm,rtm = dest_conj(lhand(concl th0)) in
                MP th0
                 (CONJ (INT_POS_RULE(rand ltm)) (INT_POS_RULE(rand rtm)))
            with Failure _ -> INST [p,p_tm; x,m_tm; y,n_tm] DIVREM_ELIM_THM in
          let th2 = CONV_RULE(COMB2_CONV(RAND_CONV BETA2_CONV)
               (funpow 2 BINDER_CONV(RAND_CONV BETA2_CONV))) th1 in
          let th3 = CONV_RULE(RAND_CONV
                     (funpow 2 BINDER_CONV INT_REDUCE_CONV)) th2 in
           CONV_RULE(RAND_CONV(BINDER_CONV(BINDER_CONV(RAND_CONV conv)))) th3
      with Failure _ -> REFL tm in
    let rec topconv tm =
      if is_forall tm || is_exists tm then BINDER_CONV topconv tm
      else conv tm in
    topconv in
  let init_CONV =
    TOP_DEPTH_CONV BETA_CONV THENC
    PRESIMP_CONV THENC
    GEN_REWRITE_CONV DEPTH_CONV [INT_GT; INT_GE] THENC
    NNF_CONV THENC DEPTH_BINOP_CONV `(\/)` CONDS_ELIM_CONV THENC
    INT_REDUCE_CONV THENC INT_DIVREM_ELIM_CONV THENC
    NNF_NORM_CONV in
  let p_tm = `p:bool`
  and not_tm = `(~)` in
  let pth = TAUT(mk_eq(mk_neg(mk_neg p_tm),p_tm)) in
  fun tm ->
    try
      let th0 = INST [tm,p_tm] pth
      and th1 = init_CONV (mk_neg tm) in
      let th2 = REAL_ARITH(mk_neg(rand(concl th1))) in
      EQ_MP th0 (EQ_MP (AP_TERM not_tm (SYM th1)) th2)
    with Failure m ->
      failwith ("INT_ARITH `" ^ (string_of_term tm) ^ "`: " ^ m);;

let INT_ARITH_TAC = CONV_TAC(EQT_INTRO o INT_ARITH);;

let ASM_INT_ARITH_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (not o is_forall o concl))) THEN
  INT_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* A few miscellaneous natural number lemmas.                                *)
(* ------------------------------------------------------------------------- *)

let BINARY_INDUCT = Miz3_inline.prove
 (`!P. P 0 /\ (!n. P n ==> P(2 * n) /\ P(2 * n + 1)) ==> !n. P n`,
  ("@binding:int.ml:2327:4:BINARY_INDUCT:0", {miz|!P. (P 0 /\ (forall n. P n ==> P (2 * n) /\ P (2 * n + 1))
==> (forall n. P n))
proof
  let P be num->bool;
  assume P 0 /\ (forall n. P n ==> P (2 * n) /\ P (2 * n + 1)) [hyp];
  forall n. (forall m. m < n ==> P m) ==> P n [sufficient]
  proof
    let n be num;
    now [branch]
      assume n = 0 [hyp2];
      thus (forall m. m < n ==> P m) ==> P n by ASM_MESON_TAC [], hyp, hyp2;
    end;
    now [branch2]
      assume n DIV 2 < n [hyp3];
      assume n = 2 * n DIV 2 [hyp4];
      thus (forall m. m < n ==> P m) ==> P n by ASM_MESON_TAC [], hyp, hyp3, hyp4;
    end;
    now [branch3]
      assume n DIV 2 < n [hyp5];
      assume n = 2 * n DIV 2 + 1 [hyp6];
      thus (forall m. m < n ==> P m) ==> P n by ASM_MESON_TAC [], hyp, hyp5, hyp6;
    end;
  qed by STRIP_ASSUME_TAC
    (ARITH_RULE
       `n = 0 \/ n DIV 2 < n /\ (n = 2 * n DIV 2 \/ n = 2 * n DIV 2 + 1)`), hyp, branch, branch2, branch3;
qed by MATCH_MP_TAC num_WF, sufficient;
|miz}));;

let NUM_CASES_BINARY = Miz3_inline.prove
 (`!P. (!n. P n) <=> (!n. P(2 * n)) /\ (!n. P(2 * n + 1))`,
  ("@binding:int.ml:2334:4:NUM_CASES_BINARY:0", {miz|!P. ((forall n. P n) <=> (forall n. P (2 * n)) /\ (forall n. P (2 * n + 1))) by MESON_TAC [ARITH_RULE `n = 2 * n DIV 2 \/ n = 2 * n DIV 2 + 1`];
|miz}));;

let num_WF_DOWN = Miz3_inline.prove
 (`!P m:num.
        (!n. m <= n ==> P n) /\
        (!n. n < m /\ (!p. n < p ==> P p) ==> P n)
        ==> (!n. P n)`,
  ("@binding:int.ml:2338:4:num_WF_DOWN:0", {miz|!(P:num->bool) (m:num).
    (!(n:num). (m:num) <= (n:num) ==> (P:num->bool) (n:num)) /\
    (!(n:num).
         (n:num) < (m:num) /\
         (!(p:num). (n:num) < (p:num) ==> (P:num->bool) (p:num))
         ==> (P:num->bool) (n:num))
    ==> (!(n:num). (P:num->bool) (n:num)) [1]
proof
  !(m:num) (P:num->bool).
      (!(n:num). (m:num) <= (n:num) ==> (P:num->bool) (n:num)) /\
      (!(n:num).
           (n:num) < (m:num) /\
           (!(p:num). (n:num) < (p:num) ==> (P:num->bool) (p:num))
           ==> (P:num->bool) (n:num))
      ==> (!(n:num). (P:num->bool) (n:num)) [2]
  proof
    let m be num;
    let P be num->bool;
    (!(n:num).
         (n:num) < (m:num) /\
         (!(p:num). (n:num) < (p:num) ==> (P:num->bool) (p:num))
         ==> (P:num->bool) (n:num))
    ==> (!(n:num). (m:num) <= (n:num) ==> (P:num->bool) (n:num))
    ==> (!(n:num). (P:num->bool) (n:num)) [3]
    proof
      assume !(n:num).
                 (n:num) < (m:num) /\
                 (!(p:num).
                      (n:num) < (p:num) ==> (P:num->bool) (p:num))
                 ==> (P:num->bool) (n:num) [4];
      assume !(n:num). (m:num) <= (n:num) ==> (P:num->bool) (n:num) [5];
      (m:num) = 0 ==> (!(n:num). (P:num->bool) (n:num)) [6]
      proof
        assume (m:num) = 0 [7];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LE_0]),5,4,7;
      ~((m:num) = 0) ==> (!(n:num). (P:num->bool) (n:num)) [8]
      proof
        assume ~((m:num) = 0) [9];
        !(i:num).
            (!(m':num).
                 (m':num) < (i:num)
                 ==> (P:num->bool) ((m:num) - 1 - (m':num)))
            ==> (P:num->bool) ((m:num) - 1 - (i:num)) [10]
        proof
          let i be num;
          (!(m':num).
               (m':num) < (i:num)
               ==> (P:num->bool) ((m:num) - 1 - (m':num)))
          ==> (m:num) - 1 - (i:num) < (m:num) /\
              (!(p:num).
                   (m:num) - 1 - (i:num) < (p:num)
                   ==> (P:num->bool) (p:num)) [11]
          proof
            assume !(m':num).
                       (m':num) < (i:num)
                       ==> (P:num->bool) ((m:num) - 1 - (m':num)) [12];
            (m:num) - 1 - (i:num) < (m:num) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),5,9,12;
            !(p:num).
                (m:num) - 1 - (i:num) < (p:num)
                ==> (P:num->bool) (p:num) [14]
            proof
              let p be num;
              (m:num) <= (p:num)
              ==> (m:num) - 1 - (i:num) < (p:num)
              ==> (P:num->bool) (p:num) [15]
              proof
                assume (m:num) <= (p:num) [16];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC []),5,9,12,16;
              ~((m:num) <= (p:num))
              ==> (m:num) - 1 - (i:num) < (p:num)
              ==> (P:num->bool) (p:num) [17]
              proof
                assume ~((m:num) <= (p:num)) [18];
                (m:num) - 1 - (i:num) < (p:num)
                ==> (P:num->bool) (p:num) [19]
                proof
                  assume (m:num) - 1 - (i:num) < (p:num) [20];
                  (m:num) - 1 - (p:num) < (i:num) [21]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),5,9,18,20;
                  ((m:num) - 1 - (p:num) < (i:num)
                   ==> (P:num->bool) (p:num))
                  ==> (P:num->bool) (p:num) [22]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),5,9,18,20,21;
                  ((m:num) - 1 - (p:num) < (i:num)
                   ==> (P:num->bool)
                       ((m:num) - 1 - ((m:num) - 1 - (p:num))))
                  ==> (P:num->bool) (p:num) [23]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "~(m <= p) ==> m - 1 - (m - 1 - p) = p")]),5,9,18,20,22;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m - 1 - p")))),5,9,12,18,20,23;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC []),5,9,12,18,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m:num <= p")),5,9,12,15,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,9,12,13,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (FIRST_X_ASSUM MATCH_MP_TAC) (ASSUME_TAC th))),5,4,9,11;
        !(i:num). (P:num->bool) ((m:num) - 1 - (i:num)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC num_WF),5,4,9,10;
        (!(i:num). (P:num->bool) ((m:num) - 1 - (i:num)))
        ==> (!(n:num). (P:num->bool) (n:num)) [25]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "~(m <= n) ==> n = m - 1 - (m - 1 - n)")]),5,4,9;
        !(n:num). (P:num->bool) (n:num) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!i. P(m - 1 - i)") MP_TAC),5,4,9,24,25;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),5,4,9,26;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m = 0")),5,4,6,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INT_REM_REM_POW_MIN = Miz3_inline.prove
 (`!x p m n. x rem (p pow m) rem (p pow n) = x rem (p pow MIN m n)`,
  ("@binding:int.ml:2357:4:INT_REM_REM_POW_MIN:0", {miz|forall x p m n. x rem p pow m rem p pow n = x rem p pow MIN m n
proof
  let x p be int;
  let m n be num;
  cases;
  suppose x = &0 [case_hyp];
  qed by ASM_REWRITE_TAC [INT_REM_ZERO], case_hyp;
  suppose ~(x = &0) [case_hyp2];
    cases;
    suppose p = &0 [case_hyp3];
      x rem (if m = 0 then &1 else &0) rem (if n = 0 then &1 else &0) =
      x rem (if m = 0 \/ n = 0 then &1 else &0) [sufficient]
      proof
        cases;
        suppose m = 0 [case_hyp4];
          cases;
          suppose n = 0 [case_hyp5];
          qed by ASM_REWRITE_TAC [INT_REM_0; INT_REM_1], case_hyp5;
          suppose ~(n = 0) [case_hyp6];
          qed by ASM_REWRITE_TAC [INT_REM_0; INT_REM_1], case_hyp6;
        end;
        suppose ~(m = 0) [case_hyp7];
        qed by ASM_REWRITE_TAC [INT_REM_0; INT_REM_1], case_hyp7;
      end;
    qed by ASM_REWRITE_TAC
      [INT_POW_ZERO; ARITH_RULE `MIN a b = 0 <=> a = 0 \/ b = 0`], case_hyp2, case_hyp3, sufficient;
    suppose ~(p = &0) [case_hyp8];
      x rem p pow m rem p pow n = x rem p pow (if n <= m then n else m) [sufficient2]
      proof
        cases;
        suppose n <= m [case_hyp9];
          x rem p pow m rem p pow n = x rem p pow n [reduced]
          proof
            now [sufficient3]
              let d be num;
              thus x rem p pow (n + d) rem p pow n = x rem p pow n by REWRITE_TAC [INT_POW_ADD; INT_REM_REM_MUL];
            end;
          qed by FIRST_X_ASSUM ((o) (CHOOSE_THEN SUBST1_TAC) (GEN_REWRITE_RULE I [LE_EXISTS])), case_hyp2, case_hyp8, case_hyp9, sufficient3;
        qed by REWRITE_TAC, case_hyp9, reduced;
        suppose ~(n <= m) [case_hyp10];
          x rem p pow m rem p pow n = x rem p pow m [reduced2]
          proof
            now [sufficient4]
              assume m < n [hyp];
              thus x rem p pow m rem p pow n = x rem p pow m
              proof
                &1 <= abs p /\ m <= n [sufficient7] by (ASM_SIMP_TAC [LT_IMP_LE] THEN ASM_INT_ARITH_TAC), case_hyp2, case_hyp8, hyp;
                abs p pow m <= abs p pow n [sufficient6] by MATCH_MP_TAC INT_POW_MONO, sufficient7;
                ~(p pow m = &0) /\ abs (p pow m) <= abs (p pow n) [sufficient5] by ASM_REWRITE_TAC [INT_POW_EQ_0; INT_ABS_POW], case_hyp2, case_hyp8, hyp, sufficient6;
              qed by MATCH_MP_TAC INT_REM_REM_LE, sufficient5;
            end;
          qed by RULE_ASSUM_TAC (REWRITE_RULE [NOT_LE]), case_hyp2, case_hyp8, case_hyp10, sufficient4;
        qed by REWRITE_TAC, case_hyp10, reduced2;
      end;
    qed by REWRITE_TAC [ARITH_RULE `MIN m n = if n <= m then n else m`], sufficient2;
  end;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Also a similar divisibility procedure for natural numbers.                *)
(* ------------------------------------------------------------------------- *)

let NUM_GCD = Miz3_inline.prove
 (`!a b. &(gcd(a,b)) = gcd(&a,&b)`,
  ("@binding:int.ml:2379:4:NUM_GCD:0", {miz|forall a b. &(gcd (a,b)) = gcd (&a,&b) by REWRITE_TAC [num_gcd; GSYM NUM_OF_INT; int_gcd];
|miz}));;

let NUM_LCM = Miz3_inline.prove
 (`!a b. &(lcm(a,b)) = lcm(&a,&b)`,
  ("@binding:int.ml:2383:4:NUM_LCM:0", {miz|forall a b. &(lcm (a,b)) = lcm (&a,&b) by REWRITE_TAC [num_lcm; GSYM NUM_OF_INT; INT_LCM_POS];
|miz}));;

let CONG = Miz3_inline.prove
 (`!x y n. (x == y) (mod n) <=> x MOD n = y MOD n`,
  ("@binding:int.ml:2387:4:CONG:0", {miz|forall x y n. (x == y) (mod n) <=> x MOD n = y MOD n by REWRITE_TAC [num_congruent; GSYM INT_REM_EQ; INT_OF_NUM_REM; INT_OF_NUM_EQ];
|miz}));;

let CONG_LMOD = Miz3_inline.prove
 (`!x y n. (x MOD n == y) (mod n) <=> (x == y) (mod n)`,
  ("@binding:int.ml:2391:4:CONG_LMOD:0", {miz|forall x y n. (x MOD n == y) (mod n) <=> (x == y) (mod n) by REWRITE_TAC [CONG; MOD_MOD_REFL];
|miz}));;

let CONG_RMOD = Miz3_inline.prove
 (`!x y n. (x == y MOD n) (mod n) <=> (x == y) (mod n)`,
  ("@binding:int.ml:2395:4:CONG_RMOD:0", {miz|forall x y n. (x == y MOD n) (mod n) <=> (x == y) (mod n) by REWRITE_TAC [CONG; MOD_MOD_REFL];
|miz}));;

let CONG_DIV2 = Miz3_inline.prove
 (`!a b m n. (a == b) (mod (m * n)) ==> (a DIV m == b DIV m) (mod n)`,
  ("@binding:int.ml:2399:4:CONG_DIV2:0", {miz|forall a b m n. (a == b) (mod (m * n)) ==> (a DIV m == b DIV m) (mod n) by SIMP_TAC [CONG; DIV_MOD];
|miz}));;

let divides = Miz3_inline.prove
 (`a divides b <=> ?x:num. b = a * x`,
  ("@binding:int.ml:2403:4:divides:0", {miz|parameter b a be num;
(num_divides:num->num->bool) (a:num) (b:num) =
(?(x:num). (b:num) = (a:num) * (x:num)) [1]
proof
  !(x:int).
      (int_of_num:num->int)(b:num) =
      (int_mul:int->int->int) ((int_of_num:num->int)(a:num)) (x:int)
      ==> (?(x:num). (b:num) = (a:num) * (x:num)) [2]
  proof
    let x be int;
    assume (int_of_num:num->int)(b:num) =
           (int_mul:int->int->int) ((int_of_num:num->int)(a:num))
           (x:int) [3];
    (int_mul:int->int->int)
    ((int_abs:int->int) ((int_of_num:num->int)(a:num)))
    ((int_abs:int->int) (x:int)) =
    (int_mul:int->int->int)
    ((int_abs:int->int) ((int_of_num:num->int)(a:num)))
    ((int_abs:int->int)
    ((int_of_num:num->int)((num_of_int:int->num)
                          ((int_abs:int->int) (x:int))))) [4]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [INT_OF_NUM_OF_INT; INT_ABS_POS; INT_ABS_ABS]),3;
    (int_abs:int->int) ((int_of_num:num->int)(b:num)) =
    (int_abs:int->int)
    ((int_of_num:num->int)((a:num) *
                           (num_of_int:int->num)
                           ((int_abs:int->int) (x:int)))) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GSYM INT_OF_NUM_MUL; INT_ABS_MUL]),3,4;
    (b:num) =
    (a:num) * (num_of_int:int->num) ((int_abs:int->int) (x:int)) [6] by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [GSYM INT_OF_NUM_EQ;
  INT_ARITH (parse_term "&m:int = &n <=> abs(&m :int) = abs(&n)")]),3,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "num_of_int(abs x)")),3,6;
  (?(x:int).
       (int_of_num:num->int)(b:num) =
       (int_mul:int->int->int) ((int_of_num:num->int)(a:num)) (x:int))
  ==> (?(x:num). (b:num) = (a:num) * (x:num)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "x:int"))),2;
  (?(x:num). (b:num) = (a:num) * (x:num))
  ==> (?(x:int).
           (int_of_num:num->int)(b:num) =
           (int_mul:int->int->int) ((int_of_num:num->int)(a:num))
           (x:int)) [8] from MESON_TAC [INT_OF_NUM_MUL; INT_OF_NUM_EQ];
  (?(x:int).
       (int_of_num:num->int)(b:num) =
       (int_mul:int->int->int) ((int_of_num:num->int)(a:num)) (x:int)) =
  (?(x:num). (b:num) = (a:num) * (x:num)) [9]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),7,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [num_divides; int_divides]),9;
|miz}));;

let DIVIDES_LE = Miz3_inline.prove
 (`!m n. m divides n ==> m <= n \/ n = 0`,
  ("@binding:int.ml:2413:4:DIVIDES_LE:0", {miz|forall m n. m divides n ==> m <= n \/ n = 0
proof
  forall m n. m <= m * n \/ m * n = 0 [sufficient] by (REWRITE_TAC
    [LE_MULT_LCANCEL;
    MULT_EQ_0;
    ARITH_RULE `m <= m * n <=> m * 1 <= m * n`] THEN ASM_ARITH_TAC);
qed by SUBGOAL_THEN `!m n. m <= m * n \/ m * n = 0`
  (fun th -> MESON_TAC [divides; th]), sufficient;
|miz}));;

let DIVIDES_LE_STRONG = Miz3_inline.prove
 (`!m n. m divides n ==> 1 <= m /\ m <= n \/ n = 0`,
  ("@binding:int.ml:2421:4:DIVIDES_LE_STRONG:0", {miz|forall m n. m divides n ==> 1 <= m /\ m <= n \/ n = 0
proof
  let m n be num;
  cases;
  suppose m = 0 [case_hyp];
    0 divides n ==> 1 <= 0 \/ n = 0 [sufficient] by (REWRITE_TAC [divides] THEN MESON_TAC [MULT_CLAUSES]), case_hyp;
  qed by ASM_SIMP_TAC [DIVIDES_LE; LE_1; LE_0], case_hyp, sufficient;
  suppose ~(m = 0) [case_hyp2];
  qed by ASM_SIMP_TAC [DIVIDES_LE; LE_1; LE_0], case_hyp2;
end;
|miz}));;

let DIVIDES_LE_IMP = Miz3_inline.prove
 (`!m n. m divides n /\ (n = 0 ==> m = 0) ==> m <= n`,
  ("@binding:int.ml:2427:4:DIVIDES_LE_IMP:0", {miz|forall m n. m divides n /\ (n = 0 ==> m = 0) ==> m <= n by MESON_TAC [DIVIDES_LE; LE_REFL];
|miz}));;

let PROPERLY_DIVIDES_LE_IMP = Miz3_inline.prove
 (`!m n. m divides n /\ ~(n = 0) /\ ~(m = n) ==> 2 * m <= n`,
  ("@binding:int.ml:2431:4:PROPERLY_DIVIDES_LE_IMP:0", {miz|forall m n. m divides n /\ ~(n = 0) /\ ~(m = n) ==> 2 * m <= n
proof
  let m n be num;
  forall x.
      n = m * x
      ==> ~(m * x = 0)
      ==> ~(m = 0) /\ ~(x = 1)
      ==> m * 2 <= m * x [sufficient3] by (SIMP_TAC [LE_MULT_LCANCEL; MULT_EQ_0] THEN ARITH_TAC);
  forall x.
      n = m * x ==> ~(m * x = 0) ==> ~(m = m * x) ==> m * 2 <= m * x [sufficient2] by REWRITE_TAC [NUM_RING `~(m = m * d) <=> ~(m = 0) /\ ~(d = 1)`], sufficient3;
  m divides n /\ ~(n = 0) /\ ~(m = n) ==> m * 2 <= n [sufficient] by SIMP_TAC [IMP_CONJ; divides; LEFT_IMP_EXISTS_THM], sufficient2;
qed by ONCE_REWRITE_TAC [MULT_SYM], sufficient;
|miz}));;

let DIVIDES_ANTISYM = Miz3_inline.prove
 (`!m n. m divides n /\ n divides m <=> m = n`,
  ("@binding:int.ml:2438:4:DIVIDES_ANTISYM:0", {miz|forall m n. m divides n /\ n divides m <=> m = n
proof
  let m n be num;
  m divides n /\ n divides m ==> m = n [forward] by (DISCH_THEN (CONJUNCTS_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE_STRONG))) THEN ARITH_TAC);
  m = n ==> m divides n /\ n divides m [backward] by (REWRITE_TAC [divides] THEN MESON_TAC [MULT_CLAUSES]);
qed by EQ_TAC, forward, backward;
|miz}));;

let DIVIDES_ONE = Miz3_inline.prove
 (`!n. n divides 1 <=> n = 1`,
  ("@binding:int.ml:2445:4:DIVIDES_ONE:0", {miz|forall n. n divides 1 <=> n = 1 by (REWRITE_TAC [divides] THEN MESON_TAC [MULT_EQ_1; MULT_CLAUSES]);
|miz}));;

let DIV_ADD = Miz3_inline.prove
 (`!d a b. d divides a \/ d divides b
           ==> (a + b) DIV d = a DIV d + b DIV d`,
  ("@binding:int.ml:2449:4:DIV_ADD:0", {miz|forall d a b.
    d divides a \/ d divides b ==> (a + b) DIV d = a DIV d + b DIV d
proof
  let d a b be num;
  cases;
  suppose d = 0 [case_hyp];
  qed by ASM_SIMP_TAC [DIV_ZERO; ADD_CLAUSES], case_hyp;
  suppose ~(d = 0) [case_hyp2];
    (exists x. a = d * x) \/ (exists x. b = d * x)
    ==> (a + b) DIV d = a DIV d + b DIV d [sufficient]
    proof
      now [first]
        let x be num;
        assume a = d * x [hyp];
        thus (a + b) DIV d = a DIV d + b DIV d by ASM_SIMP_TAC [DIV_MULT_ADD; DIV_MULT], case_hyp2, hyp;
      end;
      now [second]
        let x be num;
        assume b = d * x [hyp2];
        thus (a + b) DIV d = a DIV d + b DIV d by ASM_SIMP_TAC [DIV_MULT_ADD; DIV_MULT], case_hyp2, hyp2;
      end;
    qed by STRIP_TAC, case_hyp2, first, second;
  qed by REWRITE_TAC [divides], sufficient;
end;
|miz}));;

let DIVIDES_MOD = Miz3_inline.prove
 (`!m n. m divides n <=> n MOD m = 0`,
  ("@binding:int.ml:2457:4:DIVIDES_MOD:0", {miz|forall m n. m divides n <=> n MOD m = 0 by (REWRITE_TAC [divides; MOD_EQ_0] THEN MESON_TAC [MULT_SYM]);
|miz}));;

let DIVIDES_DIV_MULT = Miz3_inline.prove
 (`!m n. m divides n <=> ((n DIV m) * m = n)`,
  ("@binding:int.ml:2461:4:DIVIDES_DIV_MULT:0", {miz|forall m n. m divides n <=> n DIV m * m = n by REWRITE_TAC
  [GSYM INT_OF_NUM_EQ;
  GSYM INT_OF_NUM_MUL;
  GSYM INT_OF_NUM_DIV;
  INT_MUL_DIV_EQ;
  GSYM num_divides];
|miz}));;

let DIV_BY_DIV = Miz3_inline.prove
 (`!m n. ~(n = 0) /\ m divides n ==> n DIV (n DIV m) = m`,
  ("@binding:int.ml:2466:4:DIV_BY_DIV:0", {miz|forall m n. ~(n = 0) /\ m divides n ==> n DIV (n DIV m) = m by REWRITE_TAC
  [GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_DIV; num_divides; INT_DIV_BY_DIV];
|miz}));;

let DIVIDES_DIV_DIVIDES = Miz3_inline.prove
 (`!n d e. d divides n /\ (n = 0 ==> e = 0)
           ==> (n DIV d divides e <=> n divides d * e)`,
  ("@binding:int.ml:2471:4:DIVIDES_DIV_DIVIDES:0", {miz|forall n d e.
    d divides n /\ (n = 0 ==> e = 0)
    ==> (n DIV d divides e <=> n divides d * e) by REWRITE_TAC
  [GSYM INT_OF_NUM_EQ;
  GSYM INT_OF_NUM_DIV;
  num_divides;
  GSYM INT_OF_NUM_MUL;
  INT_DIVIDES_DIV_DIVIDES];
|miz}));;

let DIVIDES_DIV_SELF = Miz3_inline.prove
 (`!n d. d divides n ==> n DIV d divides n`,
  ("@binding:int.ml:2477:4:DIVIDES_DIV_SELF:0", {miz|forall n d. d divides n ==> n DIV d divides n by REWRITE_TAC [num_divides; GSYM INT_OF_NUM_DIV; INT_DIVIDES_DIV_SELF];
|miz}));;

let DIVIDES_DIVIDES_DIV = Miz3_inline.prove
 (`!n d e. d divides n ==> (e divides (n DIV d) <=> (d * e) divides n)`,
  ("@binding:int.ml:2481:4:DIVIDES_DIVIDES_DIV:0", {miz|forall n d e. d divides n ==> (e divides n DIV d <=> d * e divides n) by REWRITE_TAC
  [GSYM INT_OF_NUM_EQ;
  GSYM INT_OF_NUM_DIV;
  num_divides;
  GSYM INT_OF_NUM_MUL;
  INT_DIVIDES_DIVIDES_DIV];
|miz}));;

let DIVIDES_DIVIDES_DIV_EQ = Miz3_inline.prove
 (`!n d e:num. d divides n /\ e divides n DIV d <=> d * e divides n`,
  ("@binding:int.ml:2486:4:DIVIDES_DIVIDES_DIV_EQ:0", {miz|forall n d e. d divides n /\ e divides n DIV d <=> d * e divides n by REWRITE_TAC [num_divides; GSYM INT_OF_NUM_DIV; GSYM INT_OF_NUM_MUL; INT_DIVIDES_DIVIDES_DIV_EQ];
|miz}));;

let DIVIDES_DIVIDES_DIV_IMP = Miz3_inline.prove
 (`!n d e. d * e divides n ==> e divides n DIV d`,
  ("@binding:int.ml:2491:4:DIVIDES_DIVIDES_DIV_IMP:0", {miz|forall n d e. d * e divides n ==> e divides n DIV d by MESON_TAC [DIVIDES_DIVIDES_DIV_EQ];
|miz}));;

let MULT_DIV = Miz3_inline.prove
 (`(!m n p. p divides m ==> (m * n) DIV p = m DIV p * n) /\
   (!m n p. p divides n ==> (m * n) DIV p = m * n DIV p)`,
  ("@binding:int.ml:2495:4:MULT_DIV:0", {miz|(forall m n p. p divides m ==> (m * n) DIV p = m DIV p * n) /\
(forall m n p. p divides n ==> (m * n) DIV p = m * n DIV p)
proof
  ((forall m n p. p divides m ==> (m * n) DIV p = m DIV p * n)
   ==> (forall m n p. p divides n ==> (m * n) DIV p = m * n DIV p)) /\
  (forall m n p. p divides m ==> (m * n) DIV p = m DIV p * n) [sufficient]
  proof
    thus (forall m n p. p divides m ==> (m * n) DIV p = m DIV p * n)
    ==> (forall m n p. p divides n ==> (m * n) DIV p = m * n DIV p) by MESON_TAC [MULT_SYM];
    thus forall m n p. p divides m ==> (m * n) DIV p = m DIV p * n
    proof
      forall m n p x. m = p * x ==> ((p * x) * n) DIV p = (p * x) DIV p * n [sufficient2]
      proof
        let m n p x be num;
        cases;
        suppose p = 0 [case_hyp];
        qed by ASM_SIMP_TAC [MULT_CLAUSES; DIV_0; GSYM MULT_ASSOC; DIV_MULT], case_hyp;
        suppose ~(p = 0) [case_hyp2];
        qed by ASM_SIMP_TAC [MULT_CLAUSES; DIV_0; GSYM MULT_ASSOC; DIV_MULT], case_hyp2;
      end;
    qed by SIMP_TAC [divides; LEFT_IMP_EXISTS_THM], sufficient2;
  end;
qed by MATCH_MP_TAC (TAUT `(a ==> b) /\ a ==> a /\ b`), sufficient;
|miz}));;

let NUMBER_TAC =
  let conva = GEN_REWRITE_CONV TRY_CONV [GSYM DIVIDES_ANTISYM] in
  let rec antisym_conv tm =
    if is_forall tm || is_exists tm then BINDER_CONV antisym_conv tm
    else if is_conj tm || is_disj tm then BINOP_CONV antisym_conv tm
    else if is_imp tm then RAND_CONV antisym_conv tm
    else conva tm in
  let pth_relativize = Miz3_inline.prove
   (`((!n. P(&n)) <=> (!i:int. &0 <= i ==> P i)) /\
     ((?n. P(&n)) <=> (?i:int. &0 <= i /\ P i))`,
    ("@binding:int.ml:2510:23:__miz3_local_108214:0", {miz|parameter P be int->bool;
(!(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
(!(i:int).
     (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int)
     ==> (P:int->bool) (i:int)) /\
(?(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
(?(i:int).
     (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
     (P:int->bool) (i:int)) [1]
proof
  (!(i:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int)
       ==> ~(P:int->bool) (i:int)) =
  (!(i:int).
       ~((int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
         (P:int->bool) (i:int))) [2] by MESON_TAC [];
  (!(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
  (!(i:int).
       (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int)
       ==> (P:int->bool) (i:int)) /\
  ~(?(n:num). (P:int->bool) ((int_of_num:num->int)(n:num))) =
  ~(?(i:int).
        (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
        (P:int->bool) (i:int)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_EXISTS_THM; INT_FORALL_POS]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [TAUT (parse_term "(a <=> b) <=> (~a <=> ~b)")]),3;
|miz})) in
  let relation_conv =
   GEN_REWRITE_CONV TOP_SWEEP_CONV
    (num_divides::num_congruent::num_coprime::NUM_GCD::NUM_LCM::(map GSYM
    [INT_OF_NUM_EQ; INT_OF_NUM_LE; INT_OF_NUM_LT; INT_OF_NUM_GE; INT_OF_NUM_GT;
     INT_OF_NUM_SUC; INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_OF_NUM_POW]))
  and quantifier_conv = GEN_REWRITE_CONV DEPTH_CONV [pth_relativize] in
  REPEAT(CONJ_TAC ORELSE GEN_TAC ORELSE EQ_TAC) THEN CONV_TAC antisym_conv THEN
  W(fun (_,w) -> MAP_EVERY (fun v -> SPEC_TAC(v,v)) (frees w)) THEN
  CONV_TAC(relation_conv THENC quantifier_conv) THEN
  REWRITE_TAC[RIGHT_IMP_FORALL_THM] THEN REPEAT GEN_TAC THEN
  INTEGER_TAC;;

let NUMBER_RULE tm = prove(tm,NUMBER_TAC);;

let COPRIME_LMOD = Miz3_inline.prove
 (`!a n. coprime(a MOD n,n) <=> coprime(a,n)`,
  ("@binding:int.ml:2529:4:COPRIME_LMOD:0", {miz|forall a n. coprime (a MOD n,n) <=> coprime (a,n) by MESON_TAC
  [CONG_LMOD;
  NUMBER_RULE `(x:num == x) (mod n)`;
  NUMBER_RULE
    `(a:num == b) (mod n) /\ coprime(a,n) ==> coprime(b,n)`];
|miz}));;

let COPRIME_RMOD = Miz3_inline.prove
 (`!a n. coprime(n,a MOD n) <=> coprime(n,a)`,
  ("@binding:int.ml:2534:4:COPRIME_RMOD:0", {miz|forall a n. coprime (n,a MOD n) <=> coprime (n,a) by (ONCE_REWRITE_TAC
  [NUMBER_RULE `coprime(a:num,b) <=> coprime(b,a)`] THEN REWRITE_TAC [COPRIME_LMOD]);
|miz}));;

let INT_CONG_NUM_EXISTS = Miz3_inline.prove
 (`!x y:int.
        (y = &0 ==> &0 <= x)
        ==> ?n. (&n == x) (mod y)`,
  ("@binding:int.ml:2539:4:INT_CONG_NUM_EXISTS:0", {miz|!(x:int) y. ((y = &0 ==> &0 <= x) ==> (exists n. (&n == x) (mod y)))
proof
  let x y be int;
  assume y = &0 ==> &0 <= x [hyp];
  take num_of_int (x + abs (x * y));
  (&0 <= x + abs (x * y)
   ==> &(num_of_int (x + abs (x * y))) = x + abs (x * y))
  ==> (&(num_of_int (x + abs (x * y))) == x) (mod y) [sufficient]
  proof
    &0 <= x + abs (x * y) [first]
    proof
      (y = &0 ==> &0 <= x) ==> &0 <= x + abs (x * y) [sufficient2]
      proof
        cases;
        suppose y = &0 [case_hyp];
        qed by (ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC), case_hyp;
        suppose ~(y = &0) [case_hyp2];
          &0 <= abs x /\ &1 <= abs y [sufficient6] by ASM_INT_ARITH_TAC, case_hyp2;
          abs x * &1 <= abs x * abs y [sufficient5] by MATCH_MP_TAC INT_LE_LMUL, sufficient6;
          abs x * &1 <= abs (x * y) [sufficient4] by REWRITE_TAC [INT_ABS_MUL], sufficient5;
          &0 <= x + abs (x * y) [sufficient3] by MATCH_MP_TAC (INT_ARITH `abs(x) * &1:int <= y ==> &0 <= x + y`), sufficient4;
        qed by ASM_REWRITE_TAC [], case_hyp2, sufficient3;
      end;
    qed by MATCH_MP_TAC, sufficient2, hyp;
    &(num_of_int (x + abs (x * y))) = x + abs (x * y)
    ==> (&(num_of_int (x + abs (x * y))) == x) (mod y) [second]
    proof
      (x + abs (x * y) == x) (mod y) [sufficient7]
      proof
        y divides abs (x * y) [sufficient8]
        proof
          y divides (if &0 <= x * y then x * y else --(x * y)) [sufficient9]
          proof
            cases;
            suppose &0 <= x * y [case_hyp3];
              y divides x * y [reduced] by CONV_TAC INTEGER_RULE, hyp, case_hyp3;
            qed by REWRITE_TAC, case_hyp3, reduced;
            suppose ~(&0 <= x * y) [case_hyp4];
              y divides --(x * y) [reduced2] by CONV_TAC INTEGER_RULE, hyp, case_hyp4;
            qed by REWRITE_TAC, case_hyp4, reduced2;
          end;
        qed by REWRITE_TAC [INT_ABS], sufficient9;
      qed by REWRITE_TAC
        [INTEGER_RULE `(x + a:int == x) (mod n) <=> n divides a`], sufficient8;
    qed by DISCH_THEN SUBST1_TAC, hyp, sufficient7;
  qed by ANTS_TAC, hyp, first, second;
qed by W
  ((o)
     ((o)
        ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) INT_OF_NUM_OF_INT))
           lhand) rator) snd), hyp, sufficient;
|miz}));;

let GCD = Miz3_inline.prove
 (`!a b. (gcd(a,b) divides a /\ gcd(a,b) divides b) /\
         (!e. e divides a /\ e divides b ==> e divides gcd(a,b))`,
  ("@binding:int.ml:2557:4:GCD:0", {miz|!a b. ((gcd (a,b) divides a /\ gcd (a,b) divides b) /\
(forall e. e divides a /\ e divides b ==> e divides gcd (a,b))) by NUMBER_TAC;
|miz}));;

let coprime = Miz3_inline.prove
 (`coprime(a,b) <=> !d. d divides a /\ d divides b ==> d = 1`,
  ("@binding:int.ml:2562:4:coprime:0", {miz|parameter a b be num;
coprime (a,b) <=> (forall d. d divides a /\ d divides b ==> d = 1)
proof
  coprime (a,b) ==> (forall d. d divides a /\ d divides b ==> d = 1) [forward] by CONV_TAC NUMBER_RULE;
  (forall d. d divides a /\ d divides b ==> d = 1) ==> coprime (a,b) [backward]
  proof
    (gcd (a,b) divides a /\ gcd (a,b) divides b ==> gcd (a,b) = 1)
    ==> coprime (a,b) [sufficient] by (REWRITE_TAC [GCD] THEN NUMBER_TAC);
  qed by DISCH_THEN ((o) MP_TAC (SPEC `gcd(a,b)`)), sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition (and not much more) of primality.                              *)
(* ------------------------------------------------------------------------- *)

let prime = new_definition
  `prime(p) <=> ~(p = 1) /\ !x. x divides p ==> x = 1 \/ x = p`;;

let ONE_OR_PRIME = Miz3_inline.prove
 (`!p. p = 1 \/ prime p <=> !n. n divides p ==> n = 1 \/ n = p`,
  ("@binding:int.ml:2575:4:ONE_OR_PRIME:0", {miz|!p. (p = 1 \/ prime p <=> (forall n. n divides p ==> n = 1 \/ n = p))
proof
  let p be num;
  p = 1 \/ ~(p = 1) /\ (forall x. x divides p ==> x = 1 \/ x = p) <=>
  (forall n. n divides p ==> n = 1 \/ n = p) [sufficient]
  proof
    cases;
    suppose p = 1 [case_hyp];
    qed by ASM_REWRITE_TAC [DIVIDES_ONE], case_hyp;
    suppose ~(p = 1) [case_hyp2];
    qed by ASM_REWRITE_TAC [DIVIDES_ONE], case_hyp2;
  end;
qed by REWRITE_TAC [prime], sufficient;
|miz}));;

let ONE_OR_PRIME_DIVIDES_OR_COPRIME = Miz3_inline.prove
 (`!p. p = 1 \/ prime p <=> !n. p divides n \/ coprime(p,n)`,
  ("@binding:int.ml:2580:4:ONE_OR_PRIME_DIVIDES_OR_COPRIME:0", {miz|forall p. p = 1 \/ prime p <=> (forall n. p divides n \/ coprime (p,n))
proof
  let p be num;
  p = 1 \/ prime p ==> (forall n. p divides n \/ coprime (p,n)) [forward]
  proof
    now [first]
      assume p = 1 [hyp];
      thus forall n. p divides n \/ coprime (p,n)
      proof
        forall n. 1 divides n \/ coprime (1,n) [sufficient]
        proof
          let n be num;
        qed by (DISJ1_TAC THEN CONV_TAC NUMBER_RULE), hyp;
      qed by ASM_REWRITE_TAC [], hyp, sufficient;
    end;
    now [second]
      assume prime p [hyp2];
      thus forall n. p divides n \/ coprime (p,n) by ASM_MESON_TAC [prime; coprime], hyp2;
    end;
  qed by STRIP_TAC, first, second;
  now [backward]
    assume forall n. p divides n \/ coprime (p,n) [hyp3];
    thus p = 1 \/ prime p
    proof
      forall n. n divides p ==> n = 1 \/ n = p [sufficient2]
      proof
        let n be num;
        assume n divides p [hyp4];
        n = p \/ n = 1 [sufficient3]
        proof
          p divides n \/ coprime (p,n) [fact] by SPEC `n:num`, hyp3;
          p divides n \/ coprime (p,n) ==> n = p \/ n = 1 [sufficient4]
          proof
            (p divides n ==> n = p) /\ (coprime (p,n) ==> n = 1) [sufficient5]
            proof
              thus p divides n ==> n = p
              proof
                n divides p ==> p divides n ==> n = p [sufficient7] by CONV_TAC NUMBER_RULE;
              qed by MATCH_MP_TAC, sufficient7, hyp4;
              thus coprime (p,n) ==> n = 1
              proof
                n divides p ==> coprime (p,n) ==> n = 1 [sufficient6] by CONV_TAC NUMBER_RULE;
              qed by MATCH_MP_TAC, sufficient6, hyp4;
            end;
          qed by MATCH_MP_TAC MONO_OR, sufficient5;
        qed by MATCH_MP_TAC, sufficient4, fact;
      qed by ONCE_REWRITE_TAC [DISJ_SYM], sufficient3;
    qed by REWRITE_TAC [ONE_OR_PRIME], sufficient2;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let PRIME_COPRIME_EQ_NONDIVISIBLE = Miz3_inline.prove
 (`!p. prime p <=> !n. coprime(p,n) <=> ~(p divides n)`,
  ("@binding:int.ml:2590:4:PRIME_COPRIME_EQ_NONDIVISIBLE:0", {miz|forall p. prime p <=> (forall n. coprime (p,n) <=> ~(p divides n))
proof
  let p be num;
  cases;
  suppose p = 1 [case_hyp];
    coprime (1,1) /\ 1 divides 1 [sufficient4] by CONV_TAC NUMBER_RULE, case_hyp;
    (coprime (1,1) <=> ~(1 divides 1)) ==> false [sufficient3] by MATCH_MP_TAC (TAUT `p /\ q ==> (p <=> ~q) ==> F`), sufficient4;
    ~(forall n. coprime (1,n) <=> ~(1 divides n)) [sufficient2] by DISCH_THEN ((o) MP_TAC (SPEC `1`)), case_hyp, sufficient3;
    prime 1 <=> (forall n. coprime (1,n) <=> ~(1 divides n)) [sufficient] by ASM_REWRITE_TAC [prime], case_hyp, sufficient2;
  qed by ASM_REWRITE_TAC [], case_hyp, sufficient;
  suppose ~(p = 1) [case_hyp2];
    (p = 1 \/ prime p <=> (forall n. p divides n \/ coprime (p,n)))
    ==> (prime p <=> (forall n. coprime (p,n) <=> ~(p divides n))) [sufficient5]
    proof
      (prime p <=> (forall n. p divides n \/ coprime (p,n)))
      ==> (prime p <=> (forall n. coprime (p,n) <=> ~(p divides n))) [sufficient6]
      proof
        (forall n. p divides n \/ coprime (p,n)) <=>
        (forall n. coprime (p,n) <=> ~(p divides n)) [sufficient7]
        proof
          (forall n. p divides n \/ coprime (p,n))
          ==> (forall n. coprime (p,n) <=> ~(p divides n)) [forward]
          proof
            forall n.
                p divides n \/ coprime (p,n) ==> (coprime (p,n) <=> ~(p divides n)) [sufficient8]
            proof
              let n be num;
              ~(p = 1) ==> ~(coprime (p,n) /\ p divides n) [sufficient10] by (REWRITE_TAC [CONTRAPOS_THM] THEN CONV_TAC NUMBER_RULE);
              ~(coprime (p,n) /\ p divides n) [sufficient9] by MATCH_MP_TAC, sufficient10, case_hyp2;
            qed by MATCH_MP_TAC (TAUT `~(p /\ q) ==> q \/ p ==> (p <=> ~q)`), sufficient9;
          qed by MATCH_MP_TAC MONO_FORALL, sufficient8;
          (forall n. coprime (p,n) <=> ~(p divides n))
          ==> (forall n. p divides n \/ coprime (p,n)) [backward]
          proof
            forall n.
                (coprime (p,n) <=> ~(p divides n)) ==> p divides n \/ coprime (p,n) [sufficient11] by SIMP_TAC [TAUT `p \/ ~p`];
          qed by MATCH_MP_TAC MONO_FORALL, sufficient11;
        qed by EQ_TAC, forward, backward;
      qed by DISCH_THEN SUBST1_TAC, case_hyp2, sufficient7;
    qed by ASM_REWRITE_TAC [], case_hyp2, sufficient6;
  qed by MP_TAC (SPEC `p:num` ONE_OR_PRIME_DIVIDES_OR_COPRIME), case_hyp2, sufficient5;
end;
|miz}));;

let ZERO_ONE_OR_PRIME_DIVPROD = Miz3_inline.prove
 (`!p a b.
        p = 0 \/ p = 1 \/ prime p
        ==> (p divides (a * b) <=> p divides a \/ p divides b)`,
  ("@binding:int.ml:2602:4:ZERO_ONE_OR_PRIME_DIVPROD:0", {miz|forall p a b.
    p = 0 \/ p = 1 \/ prime p
    ==> (p divides a * b <=> p divides a \/ p divides b)
proof
  now [branch]
    let a p b be num;
    assume p = 0 [hyp];
    thus p divides a * b <=> p divides a \/ p divides b by ASM_REWRITE_TAC [NUMBER_RULE `1 divides n`; NUMBER_RULE `0 divides n <=> n = 0`; MULT_EQ_0], hyp;
  end;
  now [branch2]
    let a p b be num;
    assume p = 1 [hyp2];
    thus p divides a * b <=> p divides a \/ p divides b by ASM_REWRITE_TAC [NUMBER_RULE `1 divides n`], hyp2;
  end;
  now [branch3]
    let a p b be num;
    assume prime p [hyp3];
    thus p divides a * b <=> p divides a \/ p divides b
    proof
      p divides a * b ==> p divides a \/ p divides b [forward] by ASM_MESON_TAC
        [prime;
        coprime;
        NUMBER_RULE
          `!d a b:num. d divides (a * b) /\ coprime(d,a) ==> d divides b`], hyp3;
      p divides a \/ p divides b ==> p divides a * b [backward] by CONV_TAC NUMBER_RULE, hyp3;
    qed by EQ_TAC, forward, backward;
  end;
qed by REPEAT STRIP_TAC, branch, branch2, branch3;
|miz}));;

let ZERO_ONE_OR_PRIME = Miz3_inline.prove
 (`!p. p = 0 \/ p = 1 \/ prime p <=>
       !a b. p divides (a * b) ==> p divides a \/ p divides b`,
  ("@binding:int.ml:2612:4:ZERO_ONE_OR_PRIME:0", {miz|!(p:num).
    ((p:num) = 0 \/ (p:num) = 1 \/ (prime:num->bool) (p:num)) =
    (!(a:num) (b:num).
         (num_divides:num->num->bool) (p:num) ((a:num) * (b:num))
         ==> (num_divides:num->num->bool) (p:num) (a:num) \/
             (num_divides:num->num->bool) (p:num) (b:num)) [1]
proof
  let p be num;
  (p:num) = 0 \/ (p:num) = 1 \/ (prime:num->bool) (p:num)
  ==> (!(a:num) (b:num).
           (num_divides:num->num->bool) (p:num) ((a:num) * (b:num))
           ==> (num_divides:num->num->bool) (p:num) (a:num) \/
               (num_divides:num->num->bool) (p:num) (b:num)) [2]
    by SIMP_TAC [ZERO_ONE_OR_PRIME_DIVPROD];
  (!(a:num) (b:num).
       (num_divides:num->num->bool) (p:num) ((a:num) * (b:num))
       ==> (num_divides:num->num->bool) (p:num) (a:num) \/
           (num_divides:num->num->bool) (p:num) (b:num))
  ==> (p:num) = 0 \/ (p:num) = 1 \/ (prime:num->bool) (p:num) [3]
  proof
    assume !(a:num) (b:num).
               (num_divides:num->num->bool) (p:num) ((a:num) * (b:num))
               ==> (num_divides:num->num->bool) (p:num) (a:num) \/
                   (num_divides:num->num->bool) (p:num) (b:num) [4];
    ~((p:num) = 1) ==> ~((p:num) = 0) ==> (prime:num->bool) (p:num) [5]
    proof
      assume ~((p:num) = 1) [6];
      assume ~((p:num) = 0) [7];
      !(b:num) (a:num).
          (p:num) = (a:num) * (b:num)
          ==> (a:num) = 1 \/ (a:num) = (p:num) [8]
      proof
        let b a be num;
        (a:num) * (b:num) = (p:num)
        ==> (a:num) = 1 \/ (a:num) = (p:num) [9]
        proof
          assume (a:num) * (b:num) = (p:num) [10];
          ~((a:num) * (b:num) = 1)
          ==> ~((a:num) * (b:num) = 0)
          ==> ((num_divides:num->num->bool) ((a:num) * (b:num))
               ((a:num) * (b:num))
               ==> (num_divides:num->num->bool) ((a:num) * (b:num))
                   (a:num) \/
                   (num_divides:num->num->bool) ((a:num) * (b:num))
                   (b:num))
          ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [11]
          proof
            assume ~((a:num) * (b:num) = 1) [12];
            assume ~((a:num) * (b:num) = 0) [13];
            ~((a:num) = 1) \/ ~((b:num) = 1)
            ==> ~((a:num) = 0) /\ ~((b:num) = 0)
            ==> ((num_divides:num->num->bool) ((a:num) * (b:num))
                 ((a:num) * (b:num))
                 ==> (num_divides:num->num->bool) ((a:num) * (b:num))
                     (a:num) \/
                     (num_divides:num->num->bool) ((a:num) * (b:num))
                     (b:num))
            ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [14]
            proof
              assume ~((a:num) = 1) \/ ~((b:num) = 1) [15];
              assume ~((a:num) = 0) /\ ~((b:num) = 0) [16];
              (num_divides:num->num->bool) ((a:num) * (b:num)) (a:num)
              ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [17]
              proof
                assume (num_divides:num->num->bool) ((a:num) * (b:num))
                       (a:num) [18];
                1 <= (a:num) * (b:num) /\ ((a:num) = 0 \/ (b:num) <= 1) \/
                (a:num) = 0
                ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [19]
                  by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [MULT_CLAUSES; ARITH_RULE (parse_term "n <= 1 <=> n = 0 \\/ n = 1")]),16,15;
                1 <= (a:num) * (b:num) /\
                (a:num) * (b:num) <= (a:num) * 1 \/
                (a:num) = 0
                ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [20]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL; LE_MULT_RCANCEL]),16,15,19;
                1 <= (a:num) * (b:num) /\ (a:num) * (b:num) <= (a:num) \/
                (a:num) = 0
                ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [21] by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC
  [ARITH_RULE (parse_term "a * b <= a <=> a * b <= a * 1");
  ARITH_RULE (parse_term "a * b <= b <=> a * b <= 1 * b")]),16,15,20;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE_STRONG))),16,15,18,21;
              (num_divides:num->num->bool) ((a:num) * (b:num)) (b:num)
              ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [22]
              proof
                assume (num_divides:num->num->bool) ((a:num) * (b:num))
                       (b:num) [23];
                1 <= (a:num) * (b:num) /\ ((a:num) <= 1 \/ (b:num) = 0) \/
                (b:num) = 0
                ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [24]
                  by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [MULT_CLAUSES; ARITH_RULE (parse_term "n <= 1 <=> n = 0 \\/ n = 1")]),16,15;
                1 <= (a:num) * (b:num) /\
                (a:num) * (b:num) <= 1 * (b:num) \/
                (b:num) = 0
                ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [25]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL; LE_MULT_RCANCEL]),16,15,24;
                1 <= (a:num) * (b:num) /\ (a:num) * (b:num) <= (b:num) \/
                (b:num) = 0
                ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [26] by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC
  [ARITH_RULE (parse_term "a * b <= a <=> a * b <= a * 1");
  ARITH_RULE (parse_term "a * b <= b <=> a * b <= 1 * b")]),16,15,25;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE_STRONG))),16,15,23,26;
              (num_divides:num->num->bool) ((a:num) * (b:num)) (a:num) \/
              (num_divides:num->num->bool) ((a:num) * (b:num)) (b:num)
              ==> (a:num) = 1 \/ (a:num) = (a:num) * (b:num) [27]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (STRIP_TAC),16,15,17,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NUMBER_RULE (parse_term "(n:num) divides n")]),16,15,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [MULT_EQ_0; MULT_EQ_1; DE_MORGAN_THM])),13,12,14;
          ((num_divides:num->num->bool) (p:num) ((a:num) * (b:num))
           ==> (num_divides:num->num->bool) (p:num) (a:num) \/
               (num_divides:num->num->bool) (p:num) (b:num))
          ==> (a:num) = 1 \/ (a:num) = (p:num) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM)),7,6,10,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "a:num"; parse_term "b:num"]))),4,7,6,10,28;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC SYM)),4,7,6,9;
      !(x:num) (x':num).
          (p:num) = (x:num) * (x':num)
          ==> (x:num) = 1 \/ (x:num) = (p:num) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:num"; parse_term "b:num"]),4,7,6,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [prime; divides; LEFT_IMP_EXISTS_THM]),4,7,6,29;
    ~((p:num) = 0) ==> ~((p:num) = 1) ==> (prime:num->bool) (p:num) [30]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "p \\/ q <=> ~p ==> q")]),4,30;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Integer powers of real numbers.                                           *)
(* ------------------------------------------------------------------------- *)

make_overloadable "zpow" `:A->int->A`;;
parse_as_infix("zpow",(24,"left"));;
overload_interface ("zpow",`real_zpow:real->int->real`);;

let real_zpow = new_definition
 `(z:real) zpow (i:int) = if &0 <= i then z pow (num_of_int i)
                          else inv(z pow (num_of_int(--i)))`;;

let REAL_POW_ZPOW = Miz3_inline.prove
 (`!x n. x pow n = x zpow (&n)`,
  ("@binding:int.ml:2642:4:REAL_POW_ZPOW:0", {miz|forall x n. x pow n = x zpow &n by REWRITE_TAC [real_zpow; INT_POS; NUM_OF_INT_OF_NUM];
|miz}));;

let REAL_ZPOW_NUM = Miz3_inline.prove
 (`!x n. x zpow (&n) = x pow n`,
  ("@binding:int.ml:2646:4:REAL_ZPOW_NUM:0", {miz|forall x n. x zpow &n = x pow n by REWRITE_TAC [real_zpow; INT_POS; NUM_OF_INT_OF_NUM];
|miz}));;

let REAL_ZPOW_0 = Miz3_inline.prove
 (`!x:real. x zpow (&0) = &1`,
  ("@binding:int.ml:2650:4:REAL_ZPOW_0:0", {miz|forall x. x zpow &0 = &1 by REWRITE_TAC [REAL_ZPOW_NUM; real_pow];
|miz}));;

let REAL_ZPOW_1 = Miz3_inline.prove
 (`!x:real. x zpow (&1) = x`,
  ("@binding:int.ml:2654:4:REAL_ZPOW_1:0", {miz|forall x. x zpow &1 = x by REWRITE_TAC [REAL_ZPOW_NUM; REAL_POW_1];
|miz}));;

let REAL_ZPOW_2 = Miz3_inline.prove
 (`!x:real. x zpow (&2) = x * x`,
  ("@binding:int.ml:2658:4:REAL_ZPOW_2:0", {miz|forall x. x zpow &2 = x * x by REWRITE_TAC [REAL_ZPOW_NUM; REAL_POW_2];
|miz}));;

let REAL_ZPOW_ONE = Miz3_inline.prove
 (`!n. &1 zpow n = &1`,
  ("@binding:int.ml:2662:4:REAL_ZPOW_ONE:0", {miz|forall n. &1 zpow n = &1 by REWRITE_TAC [real_zpow; REAL_POW_ONE; REAL_INV_1; COND_ID];
|miz}));;

let REAL_ZPOW_NEG = Miz3_inline.prove
 (`!x n. x zpow (--n) = inv(x zpow n)`,
  ("@binding:int.ml:2666:4:REAL_ZPOW_NEG:0", {miz|forall x n. x zpow --n = inv (x zpow n)
proof
  let x be real;
  let n be int;
  cases;
  suppose n = &0 [case_hyp];
  qed by ASM_REWRITE_TAC [INT_NEG_0; REAL_ZPOW_0; REAL_INV_1], case_hyp;
  suppose ~(n = &0) [case_hyp2];
    (if &0 <= n then inv (x pow num_of_int n) else x pow num_of_int (--n)) =
    inv
    (if &0 <= n then x pow num_of_int n else inv (x pow num_of_int (--n))) [sufficient] by MESON_TAC [REAL_INV_INV], case_hyp2;
  qed by ASM_SIMP_TAC
    [real_zpow;
    COND_SWAP;
    INT_NEG_NEG;
    INT_ARITH `~(n:int = &0) ==> (&0 <= --n <=> ~(&0 <= n))`], case_hyp2, sufficient;
end;
|miz}));;

let REAL_ZPOW_MINUS1 = Miz3_inline.prove
 (`!x. x zpow --(&1) = inv x`,
  ("@binding:int.ml:2674:4:REAL_ZPOW_MINUS1:0", {miz|forall x. x zpow -- &1 = inv x by REWRITE_TAC [REAL_ZPOW_NEG; REAL_ZPOW_1];
|miz}));;

let REAL_ZPOW_ZERO = Miz3_inline.prove
 (`!n. &0 zpow n = if n = &0 then &1 else &0`,
  ("@binding:int.ml:2678:4:REAL_ZPOW_ZERO:0", {miz|forall n. &0 zpow n = (if n = &0 then &1 else &0)
proof
  (forall n.
       (&0 :real) pow n = (if &n = (&0 :int) then &1 else (&0 :real))) /\
  (forall n.
       inv ((&0 :real) pow n) =
       (if -- &n = (&0 :int) then &1 else (&0 :real))) [sufficient] by (REWRITE_TAC [REAL_POW_ZERO; INT_NEG_EQ_0; INT_OF_NUM_EQ] THEN MESON_TAC [REAL_INV_0; REAL_INV_1]);
qed by REWRITE_TAC [FORALL_INT_CASES; REAL_ZPOW_NEG; REAL_ZPOW_NUM], sufficient;
|miz}));;

let REAL_ZPOW_POW = Miz3_inline.prove
 (`(!(x:real) n. x zpow (&n) = x pow n) /\
   (!(x:real) n. x zpow (-- &n) = inv(x pow n))`,
  ("@binding:int.ml:2684:4:REAL_ZPOW_POW:0", {miz|(forall x n. x zpow &n = x pow n) /\
(forall x n. x zpow -- &n = inv (x pow n)) by REWRITE_TAC [REAL_ZPOW_NEG; REAL_ZPOW_NUM];
|miz}));;

let REAL_INV_ZPOW = Miz3_inline.prove
 (`!(x:real) n. inv(x zpow n) = inv(x) zpow n`,
  ("@binding:int.ml:2689:4:REAL_INV_ZPOW:0", {miz|forall x n. inv (x zpow n) = inv x zpow n by REWRITE_TAC [FORALL_INT_CASES; REAL_ZPOW_POW; REAL_INV_POW; REAL_INV_INV];
|miz}));;

let REAL_ZPOW_INV = Miz3_inline.prove
 (`!(x:real) n. inv x zpow n = inv(x zpow n)`,
  ("@binding:int.ml:2694:4:REAL_ZPOW_INV:0", {miz|forall x n. inv x zpow n = inv (x zpow n) by REWRITE_TAC [REAL_INV_ZPOW];
|miz}));;

let REAL_ZPOW_ZPOW = Miz3_inline.prove
 (`!(x:real) m n. (x zpow m) zpow n = x zpow (m * n)`,
  ("@binding:int.ml:2698:4:REAL_ZPOW_ZPOW:0", {miz|forall x m n. x zpow m zpow n = x zpow (m * n)
proof
  forall x.
      (forall n.
           (forall n'. x zpow &n zpow &n' = x zpow (&n * &n')) /\
           (forall n'. x zpow &n zpow -- &n' = x zpow --(&n * &n'))) /\
      (forall n.
           (forall n'. x zpow -- &n zpow &n' = x zpow --(&n * &n')) /\
           (forall n'. x zpow -- &n zpow -- &n' = x zpow (&n * &n'))) [sufficient] by REWRITE_TAC [REAL_ZPOW_POW; REAL_INV_POW; INT_OF_NUM_MUL; REAL_INV_INV; REAL_POW_POW];
qed by REWRITE_TAC [FORALL_INT_CASES; INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG], sufficient;
|miz}));;

let REAL_ZPOW_MUL = Miz3_inline.prove
 (`!(x:real) (y:real) n. (x * y) zpow n = x zpow n * y zpow n`,
  ("@binding:int.ml:2704:4:REAL_ZPOW_MUL:0", {miz|forall x y n. (x * y) zpow n = x zpow n * y zpow n by REWRITE_TAC [FORALL_INT_CASES; REAL_ZPOW_POW; REAL_POW_MUL; REAL_INV_MUL];
|miz}));;

let REAL_ZPOW_DIV = Miz3_inline.prove
 (`!(x:real) (y:real) n. (x / y) zpow n = x zpow n / y zpow n`,
  ("@binding:int.ml:2708:4:REAL_ZPOW_DIV:0", {miz|forall x y n. (x / y) zpow n = x zpow n / y zpow n by REWRITE_TAC [real_div; REAL_INV_ZPOW; REAL_ZPOW_MUL];
|miz}));;

let REAL_ZPOW_ADD = Miz3_inline.prove
 (`!(x:real) m n.
        ~(x = &0) ==> x zpow (m + n) = x zpow m * x zpow n`,
  ("@binding:int.ml:2712:4:REAL_ZPOW_ADD:0", {miz|forall x m n. ~(x = &0) ==> x zpow (m + n) = x zpow m * x zpow n
proof
  forall x.
      (forall n.
           (forall n'.
                ~(x = &0) ==> x zpow &(n + n') = x zpow &n * x zpow &n') /\
           (forall n'.
                ~(x = &0)
                ==> x zpow (&n + -- &n') = x zpow &n * x zpow -- &n')) /\
      (forall n.
           (forall n'.
                ~(x = &0)
                ==> x zpow (-- &n + &n') = x zpow -- &n * x zpow &n') /\
           (forall n'.
                ~(x = &0)
                ==> x zpow -- &(n + n') = x zpow -- &n * x zpow -- &n')) [sufficient]
  proof
    forall x.
        (forall n n'.
             ~(x = &0) ==> x zpow (&n + -- &n') = x pow n * inv (x pow n')) /\
        (forall n n'.
             ~(x = &0) ==> x zpow (-- &n + &n') = inv (x pow n) * x pow n') [sufficient2]
    proof
      let x be real;
      (forall n' n.
           ~(x = &0) ==> x zpow (&n + -- &n') = x pow n * inv (x pow n')) /\
      (forall n n'.
           ~(x = &0) ==> x zpow (-- &n + &n') = inv (x pow n) * x pow n') [sufficient3]
      proof
        (forall n' n.
             ~(x = &0) ==> x zpow (-- &n' + &n) = inv (x pow n') * x pow n) /\
        (forall n n'.
             ~(x = &0) ==> x zpow (-- &n + &n') = inv (x pow n) * x pow n') [sufficient4]
        proof
          ~(x = &0)
          ==> (forall n' n. x zpow (-- &n' + &n) = inv (x pow n') * x pow n) [sufficient5]
          proof
            assume ~(x = &0) [hyp];
            (forall n' n.
                 x zpow (-- &n' + &n) = inv (x pow n') * x pow n <=>
                 x zpow (-- &n + &n') = inv (x pow n) * x pow n') /\
            (forall n' n.
                 n' <= n ==> x zpow (-- &n' + &n) = inv (x pow n') * x pow n) [sufficient6]
            proof
              thus forall n' n.
                  x zpow (-- &n' + &n) = inv (x pow n') * x pow n <=>
                  x zpow (-- &n + &n') = inv (x pow n) * x pow n'
              proof
                let n' n be num;
                x zpow --(-- &n' + &n) = x pow n' * inv (x pow n) <=>
                x zpow (-- &n + &n') = inv (x pow n) * x pow n' [sufficient11] by REWRITE_TAC [INT_ARITH `--(--x + y):int = --y + x`; REAL_MUL_AC];
                inv (x zpow (-- &n' + &n)) = inv (inv (x pow n') * x pow n) <=>
                x zpow (-- &n + &n') = inv (x pow n) * x pow n' [sufficient10] by REWRITE_TAC [REAL_INV_MUL; REAL_INV_INV; GSYM REAL_ZPOW_NEG], sufficient11;
              qed by GEN_REWRITE_TAC LAND_CONV [GSYM REAL_EQ_INV2], hyp, sufficient10;
              thus forall n' n.
                  n' <= n ==> x zpow (-- &n' + &n) = inv (x pow n') * x pow n
              proof
                now [sufficient7]
                  let n p be num;
                  thus n <= p ==> x zpow (-- &n + &p) = inv (x pow n) * x pow p
                  proof
                    forall d. p = n + d ==> x zpow &d = inv (x pow n) * x pow (n + d) [sufficient9] by (REWRITE_TAC [REAL_POW_ADD; REAL_ZPOW_NUM; REAL_MUL_ASSOC] THEN ASM_SIMP_TAC [REAL_MUL_LINV; REAL_POW_EQ_0; REAL_MUL_LID]), hyp;
                    forall d. p = n + d ==> x zpow (-- &n + &p) = inv (x pow n) * x pow p [sufficient8] by SIMP_TAC
                      [GSYM INT_OF_NUM_ADD; ARITH_RULE `--n + (n + m):int = m`], hyp, sufficient9;
                  qed by REWRITE_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM], sufficient8;
                end;
              qed by MAP_EVERY X_GEN_TAC [`n:num`; `p:num`], hyp, sufficient7;
            end;
          qed by MATCH_MP_TAC WLOG_LE, sufficient6;
        qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient5;
      qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [REAL_MUL_SYM; INT_ADD_SYM], sufficient4;
    qed by GEN_REWRITE_TAC LAND_CONV [SWAP_FORALL_THM], sufficient3;
  qed by REWRITE_TAC [REAL_ZPOW_POW; REAL_POW_ADD; REAL_INV_MUL], sufficient2;
qed by REWRITE_TAC [FORALL_INT_CASES; GSYM INT_NEG_ADD; INT_OF_NUM_ADD], sufficient;
|miz}));;

let REAL_ZPOW_SUB = Miz3_inline.prove
 (`!(x:real) m n.
        ~(x = &0) ==> x zpow (m - n) = x zpow m / x zpow n`,
  ("@binding:int.ml:2733:4:REAL_ZPOW_SUB:0", {miz|forall x m n. ~(x = &0) ==> x zpow (m - n) = x zpow m / x zpow n by SIMP_TAC [INT_SUB; REAL_ZPOW_ADD; REAL_ZPOW_NEG; real_div];
|miz}));;

let REAL_ZPOW_LE = Miz3_inline.prove
 (`!x n. &0 <= x ==> &0 <= x zpow n`,
  ("@binding:int.ml:2738:4:REAL_ZPOW_LE:0", {miz|forall x n. &0 <= x ==> &0 <= x zpow n by SIMP_TAC [FORALL_INT_CASES; REAL_ZPOW_POW; REAL_LE_INV_EQ; REAL_POW_LE];
|miz}));;

let REAL_ZPOW_LT = Miz3_inline.prove
 (`!x n. &0 < x ==> &0 < x zpow n`,
  ("@binding:int.ml:2742:4:REAL_ZPOW_LT:0", {miz|forall x n. &0 < x ==> &0 < x zpow n by SIMP_TAC [FORALL_INT_CASES; REAL_ZPOW_POW; REAL_LT_INV_EQ; REAL_POW_LT];
|miz}));;

let REAL_ZPOW_EQ_0 = Miz3_inline.prove
 (`!x n. x zpow n = &0 <=> x = &0 /\ ~(n = &0)`,
  ("@binding:int.ml:2746:4:REAL_ZPOW_EQ_0:0", {miz|forall x n. x zpow n = &0 <=> x = &0 /\ ~(n = &0) by REWRITE_TAC [FORALL_INT_CASES; REAL_ZPOW_POW; REAL_INV_EQ_0; INT_NEG_EQ_0; REAL_POW_EQ_0; INT_OF_NUM_EQ];
|miz}));;

let REAL_ABS_ZPOW = Miz3_inline.prove
 (`!x n. abs(x zpow n) = abs(x) zpow n`,
  ("@binding:int.ml:2751:4:REAL_ABS_ZPOW:0", {miz|forall x n. abs (x zpow n) = abs x zpow n by REWRITE_TAC [FORALL_INT_CASES; REAL_ZPOW_POW; REAL_ABS_INV; REAL_ABS_POW];
|miz}));;

let REAL_SGN_ZPOW = Miz3_inline.prove
 (`!x n. real_sgn(x zpow n) = real_sgn(x) zpow n`,
  ("@binding:int.ml:2755:4:REAL_SGN_ZPOW:0", {miz|forall x n. real_sgn (x zpow n) = real_sgn x zpow n
proof
  forall x.
      (forall n. real_sgn (x pow n) = real_sgn x pow n) /\
      (forall n. real_sgn (inv (x pow n)) = inv (real_sgn x pow n)) [sufficient] by REWRITE_TAC [GSYM REAL_SGN_POW; REAL_SGN_INV; REAL_INV_SGN];
qed by REWRITE_TAC [FORALL_INT_CASES; REAL_ZPOW_POW], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Make sure we give priority to N.                                          *)
(* ------------------------------------------------------------------------- *)

prioritize_num();;

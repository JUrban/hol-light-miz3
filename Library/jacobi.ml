(* ========================================================================= *)
(* Jacobi symbols for N and Z, taking in Legendre symbols as a special case. *)
(* ========================================================================= *)

needs "Library/primitive.ml";;

(* ------------------------------------------------------------------------- *)
(* Some fairly generic lemmas, but it's not quite clear where to put them.   *)
(* ------------------------------------------------------------------------- *)

let COPRIME_IPRODUCT = Miz3_inline.prove
 (`!s (a:A->int) n.
        (!i. i IN s ==> coprime(n,a i)) ==> coprime(n,iproduct s a)`,
  ("@binding:Library/jacobi.ml:11:4:COPRIME_IPRODUCT:0", {miz|!(s:A->bool) (a:A->int) (n:int). ((forall i. i IN s ==> coprime (n,a i)) ==> coprime (n,iproduct s a))
proof
  let s be A->bool;
  let a be A->int;
  let n be int;
  forall x y. coprime (n,x) ==> coprime (n,y) ==> coprime (n,x * y) [sufficient3] by CONV_TAC INTEGER_RULE;
  ((forall x y. coprime (n,x) ==> coprime (n,y) ==> coprime (n,x * y))
   ==> (forall a'. a' IN s ==> coprime (n,a a'))
   ==> coprime (n,iproduct s a))
  ==> (forall i. i IN s ==> coprime (n,a i))
  ==> coprime (n,iproduct s a) [sufficient2] by DISCH_THEN MATCH_MP_TAC, sufficient3;
  ((\i. coprime (n,i)) (&1) /\
   (forall x y.
        (\i. coprime (n,i)) x /\ (\i. coprime (n,i)) y
        ==> (\i. coprime (n,i)) (x * y)) /\
   (forall a'. a' IN s ==> (\i. coprime (n,i)) (a a'))
   ==> (\i. coprime (n,i)) (iproduct s a))
  ==> (forall i. i IN s ==> coprime (n,a i))
  ==> coprime (n,iproduct s a) [sufficient] by REWRITE_TAC [INT_COPRIME_1; IMP_CONJ], sufficient2;
qed by MP_TAC
  (ISPECL
     [parse_term "\\i:int. coprime(n,i)";
     parse_term "a:A->int";
     parse_term "s:A->bool"] IPRODUCT_CLOSED), sufficient;
|miz}));;

let CONG_IPRODUCT = Miz3_inline.prove
 (`!s (a:A->int) (b:A->int) n.
        FINITE s /\
        (!i. i IN s ==> (a i == b i) (mod n))
        ==> (iproduct s a == iproduct s b) (mod n)`,
  ("@binding:Library/jacobi.ml:20:4:CONG_IPRODUCT:0", {miz|!(s:A->bool) (a:A->int) (b:A->int) (n:int).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(i:A).
         (i:A) IN (s:A->bool)
         ==> ((a:A->int) (i:A) == (b:A->int) (i:A))
             ((int_mod:int->int->int->bool) (n:int)))
    ==> ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (a:A->int) ==
         (iproduct:(A->bool)->(A->int)->int) (s:A->bool) (b:A->int))
        ((int_mod:int->int->int->bool) (n:int)) [1]
proof
  !(a:A->int) (b:A->int) (s:A->bool) (n:int).
      (!(i:A).
           (i:A) IN (s:A->bool)
           ==> ((a:A->int) (i:A) == (b:A->int) (i:A))
               ((int_mod:int->int->int->bool) (n:int)))
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (a:A->int) ==
           (iproduct:(A->bool)->(A->int)->int) (s:A->bool) (b:A->int))
          ((int_mod:int->int->int->bool) (n:int)) [2]
  proof
    let a b be A->int;
    let s be A->bool;
    let n be int;
    assume !(i:A).
               (i:A) IN (s:A->bool)
               ==> ((a:A->int) (i:A) == (b:A->int) (i:A))
                   ((int_mod:int->int->int->bool) (n:int)) [3];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [4];
    ((int_of_num:num->int)1 == (int_of_num:num->int)1)
    ((int_mod:int->int->int->bool) (n:int)) /\
    (!(m:int) (n':int) (m':int) (n'':int).
         ((m:int) == (n':int)) ((int_mod:int->int->int->bool) (n:int)) /\
         ((m':int) == (n'':int))
         ((int_mod:int->int->int->bool) (n:int))
         ==> ((int_mul:int->int->int) (m:int) (m':int) ==
              (int_mul:int->int->int) (n':int) (n'':int))
             ((int_mod:int->int->int->bool) (n:int))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INTEGER_RULE),4,3;
    (((int_of_num:num->int)1 == (int_of_num:num->int)1)
     ((int_mod:int->int->int->bool) (n:int)) /\
     (!(m:int) (n':int) (m':int) (n'':int).
          ((m:int) == (n':int)) ((int_mod:int->int->int->bool) (n:int)) /\
          ((m':int) == (n'':int))
          ((int_mod:int->int->int->bool) (n:int))
          ==> ((int_mul:int->int->int) (m:int) (m':int) ==
               (int_mul:int->int->int) (n':int) (n'':int))
              ((int_mod:int->int->int->bool) (n:int)))
     ==> ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (a:A->int) ==
          (iproduct:(A->bool)->(A->int)->int) (s:A->bool) (b:A->int))
         ((int_mod:int->int->int->bool) (n:int)))
    ==> ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (a:A->int) ==
         (iproduct:(A->bool)->(A->int)->int) (s:A->bool) (b:A->int))
        ((int_mod:int->int->int->bool) (n:int)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN MATCH_MP_TAC),4,3,5;
    ((\(i:int) (j:int).
          ((i:int) == (j:int)) ((int_mod:int->int->int->bool) (n:int)))
     ((int_of_num:num->int)1)
     ((int_of_num:num->int)1) /\
     (!(m:int) (n':int) (m':int) (n'':int).
          (\(i:int) (j:int).
               ((i:int) == (j:int))
               ((int_mod:int->int->int->bool) (n:int)))
          (m:int)
          (n':int) /\
          (\(i:int) (j:int).
               ((i:int) == (j:int))
               ((int_mod:int->int->int->bool) (n:int)))
          (m':int)
          (n'':int)
          ==> (\(i:int) (j:int).
                   ((i:int) == (j:int))
                   ((int_mod:int->int->int->bool) (n:int)))
              ((int_mul:int->int->int) (m:int) (m':int))
              ((int_mul:int->int->int) (n':int) (n'':int))) /\
     (FINITE:(A->bool)->bool) (s:A->bool) /\
     (!(i:A).
          (i:A) IN (s:A->bool)
          ==> (\(i:int) (j:int).
                   ((i:int) == (j:int))
                   ((int_mod:int->int->int->bool) (n:int)))
              ((a:A->int) (i:A))
              ((b:A->int) (i:A)))
     ==> (\(i:int) (j:int).
              ((i:int) == (j:int))
              ((int_mod:int->int->int->bool) (n:int)))
         ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (a:A->int))
         ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (b:A->int)))
    ==> ((iproduct:(A->bool)->(A->int)->int) (s:A->bool) (a:A->int) ==
         (iproduct:(A->bool)->(A->int)->int) (s:A->bool) (b:A->int))
        ((int_mod:int->int->int->bool) (n:int)) [7]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [])),4,3,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\i j:int. (i == j) (mod n)";
     parse_term "a:A->int";
     parse_term "b:A->int";
     parse_term "s:A->bool"] IPRODUCT_RELATED)),4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The definition over N (with the range still being Z).                     *)
(* ------------------------------------------------------------------------- *)

let jacobi = new_definition
 `(jacobi:num#num->int)(a,n) =
        if n = 0 then if a = 1 then &1 else &0
        else iproduct {p | prime p /\ p divides n}
                      (\p. (if p divides a then &0
                            else if ?x. (x EXP 2 == a) (mod p) then &1
                            else --(&1)) pow index p n)`;;

let JACOBI_BOUND = Miz3_inline.prove
 (`!a n. abs(jacobi(a,n)) <= &1`,
  ("@binding:Library/jacobi.ml:43:4:JACOBI_BOUND:0", {miz|forall a n. abs (jacobi (a,n)) <= &1
proof
  let a n be num;
  abs
  (if n = 0
   then if a = 1 then &1 else &0
   else iproduct {p | prime p /\ p divides n}
        (\p.
             (if p divides a
              then &0
              else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) pow
             index p n)) <=
  &1 [sufficient]
  proof
    now [sufficient2]
      assume ~(n = 0) [hyp];
      thus abs
      (iproduct {p | prime p /\ p divides n}
      (\p.
           (if p divides a
            then &0
            else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) pow
           index p n)) <=
      &1
      proof
        iproduct {p | prime p /\ p divides n}
        (\x.
             abs
             ((if x divides a
               then &0
               else if exists x'. (x' EXP 2 == a) (mod x) then &1 else -- &1) pow
              index x n)) <=
        &1 [sufficient3]
        proof
          ((((/\) :bool->bool->bool)
            ((FINITE :(num->bool)->bool)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                    (((num_divides :num->num->bool) (p :num)) (n :num))))
                  (p :num))))))))
           (((!) :(num->bool)->bool)
            (\(x :num).
             ((((==>) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num)) (n :num))))
                     (p :num))))))))
              ((((/\) :bool->bool->bool)
                (((int_le :int->int->bool)
                  ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))
                 ((\(x :num).
                   ((int_abs :int->int)
                    (((int_pow :int->num->int)
                      ((((COND :bool->int->int->int)
                         (((num_divides :num->num->bool) (x :num)) (a :num)))
                        ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))
                       ((((COND :bool->int->int->int)
                          (((?) :(num->bool)->bool)
                           (\(x' :num).
                            (((((==) :num->num->(num->num->bool)->bool)
                               ((((EXP) :num->num->num) (x' :num))
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                              (a :num))
                             ((num_mod :num->num->num->bool) (x :num))))))
                         ((int_of_num :num->int)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                        ((int_neg :int->int)
                         ((int_of_num :num->int)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
                     (((index :num->num->num) (x :num)) (n :num))))) (x :num))))
               (((int_le :int->int->bool)
                 ((\(x :num).
                   ((int_abs :int->int)
                    (((int_pow :int->num->int)
                      ((((COND :bool->int->int->int)
                         (((num_divides :num->num->bool) (x :num)) (a :num)))
                        ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))
                       ((((COND :bool->int->int->int)
                          (((?) :(num->bool)->bool)
                           (\(x' :num).
                            (((((==) :num->num->(num->num->bool)->bool)
                               ((((EXP) :num->num->num) (x' :num))
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                              (a :num))
                             ((num_mod :num->num->num->bool) (x :num))))))
                         ((int_of_num :num->int)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                        ((int_neg :int->int)
                         ((int_of_num :num->int)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
                     (((index :num->num->num) (x :num)) (n :num))))) (x :num)))
                ((int_of_num :num->int)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))) [sufficient4]
          proof
            forall p.
                prime p /\ p divides n
                ==> abs
                    ((if p divides a
                      then (&0 :int)
                      else if exists x'. (x' EXP 2 == a) (mod p) then &1 else -- &1) pow
                     index p n) <=
                    &1 [sufficient5]
            proof
              let p be num;
              assume prime p /\ p divides n [hyp2];
              (&0 :int) <=
              abs
              (if p divides a
               then (&0 :int)
               else if exists x'. (x' EXP 2 == a) (mod p) then &1 else -- &1) /\
              abs
              (if p divides a
               then (&0 :int)
               else if exists x'. (x' EXP 2 == a) (mod p) then &1 else -- &1) <=
              &1 [sufficient7] by INT_ARITH_TAC, hyp, hyp2;
              abs
              (if p divides a
               then (&0 :int)
               else if exists x'. (x' EXP 2 == a) (mod p) then &1 else -- &1) pow
              index p n <=
              &1 [sufficient6] by MATCH_MP_TAC INT_POW_1_LE, sufficient7;
            qed by REWRITE_TAC [INT_ABS_POW], sufficient6;
          qed by ASM_SIMP_TAC [FINITE_SPECIAL_DIVISORS; FORALL_IN_GSPEC; INT_ABS_POS], hyp, sufficient5;
        qed by MATCH_MP_TAC IPRODUCT_LE_1, sufficient4;
      qed by ASM_SIMP_TAC [GSYM IPRODUCT_ABS; FINITE_SPECIAL_DIVISORS], hyp, sufficient3;
    end;
  qed by REPEAT
    (then_ (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))
       (CONV_TAC INT_REDUCE_CONV)), sufficient2;
qed by REWRITE_TAC [jacobi], sufficient;
|miz}));;

let JACOBI_CASES = Miz3_inline.prove
 (`!a n. jacobi(a,n) = -- &1 \/ jacobi(a,n) = &0 \/ jacobi(a,n) = &1`,
  ("@binding:Library/jacobi.ml:54:4:JACOBI_CASES:0", {miz|forall a n.
    jacobi (a,n) = -- &1 \/ jacobi (a,n) = &0 \/ jacobi (a,n) = &1
proof
  (forall a n. abs (jacobi (a,n)) <= &1)
  ==> (forall a n.
           jacobi (a,n) = -- &1 \/ jacobi (a,n) = &0 \/ jacobi (a,n) = &1) [sufficient]
  proof
    now [sufficient2]
      let a n be num;
      thus abs (jacobi (a,n)) <= &1
      ==> jacobi (a,n) = -- &1 \/ jacobi (a,n) = &0 \/ jacobi (a,n) = &1 by INT_ARITH_TAC;
    end;
  qed by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient2;
qed by MP_TAC JACOBI_BOUND, sufficient;
|miz}));;

let JACOBI_PRIME = Miz3_inline.prove
 (`!a p. prime p
         ==> jacobi(a,p) =
             if p divides a then &0
             else if ?x. (x EXP 2 == a) (mod p) then &1
             else --(&1)`,
  ("@binding:Library/jacobi.ml:59:4:JACOBI_PRIME:0", {miz|!(a:num) (p:num). (prime p
==> jacobi (a,p) =
    (if p divides a
     then &0
     else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1))
proof
  let a p be num;
  assume prime p [hyp];
  iproduct {p' | prime p' /\ p' divides p}
  (\p'.
       (if p' divides a
        then &0
        else if exists x. (x EXP 2 == a) (mod p') then &1 else -- &1) pow
       index p' p) =
  (if p divides a
   then &0
   else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) [sufficient]
  proof
    iproduct {p' | ~(prime p' ==> ~(p' divides p))}
    (\p'.
         (if p' divides a
          then &0
          else if exists x. (x EXP 2 == a) (mod p') then &1 else -- &1) pow
         index p' p) =
    (if p divides a
     then &0
     else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) [sufficient2]
    proof
      iproduct {p' | ~(prime p' ==> ~(p' = p))}
      (\p'.
           (if p' divides a
            then &0
            else if exists x. (x EXP 2 == a) (mod p') then &1 else -- &1) pow
           index p' p) =
      (if p divides a
       then &0
       else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) [sufficient3]
      proof
        iproduct {p' | prime p /\ p' = p}
        (\p'.
             (if p' divides a
              then &0
              else if exists x. (x EXP 2 == a) (mod p') then &1 else -- &1) pow
             index p' p) =
        (if p divides a
         then &0
         else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) [sufficient4]
        proof
          (if p divides a
           then (&0 :int)
           else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) pow
          (if p <= 1 then 0 else 1) =
          (if p divides a
           then (&0 :int)
           else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) [sufficient5]
          proof
            cases;
            suppose p <= 1 [case_hyp];
              2 <= p
              ==> (if p divides a
                   then (&0 :int)
                   else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) pow
                  0 =
                  (if p divides a
                   then (&0 :int)
                   else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) [sufficient7] by ASM_ARITH_TAC, case_hyp;
              (if p divides a
               then (&0 :int)
               else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) pow
              0 =
              (if p divides a
               then (&0 :int)
               else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) [sufficient6] by FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP PRIME_GE_2)), hyp, case_hyp, sufficient7;
            qed by ASM_REWRITE_TAC [INT_POW_1], hyp, case_hyp, sufficient6;
            suppose ~(p <= 1) [case_hyp2];
            qed by ASM_REWRITE_TAC [INT_POW_1], case_hyp2;
          end;
        qed by ASM_REWRITE_TAC [SING_GSPEC; IPRODUCT_SING; INDEX_REFL], hyp, sufficient5;
      qed by REWRITE_TAC
        [MESON [] (parse_term "~(prime q ==> ~(q = p)) <=> prime p /\\ q = p")], hyp, sufficient4;
    qed by ASM_SIMP_TAC [DIVIDES_PRIME_PRIME], hyp, sufficient3;
  qed by ONCE_REWRITE_TAC
    [SET_RULE (parse_term "{x | P x /\\ Q x} = {x | ~(P x ==> ~Q x)}")], hyp, sufficient2;
qed by ASM_SIMP_TAC [jacobi; PRIME_IMP_NZ], hyp, sufficient;
|miz}));;

let JACOBI = Miz3_inline.prove
 (`!a n. jacobi(a,n) =
         if n = 0 then if a = 1 then &1 else &0
         else iproduct {p | prime p /\ p divides n}
                       (\p. jacobi(a,p) pow index p n)`,
  ("@binding:Library/jacobi.ml:73:4:JACOBI:0", {miz|!(a:num) (n:num). (jacobi (a,n) =
(if n = 0
 then if a = 1 then &1 else &0
 else iproduct {p | prime p /\ p divides n}
      (\p. jacobi (a,p) pow index p n)))
proof
  let a n be num;
  ((((=) :int->int->bool)
    ((((COND :bool->int->int->int)
       ((((=) :num->num->bool) (n :num)) ((NUMERAL :num->num) (_0 :num))))
      ((((COND :bool->int->int->int)
         ((((=) :num->num->bool) (a :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((int_of_num :num->int)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))
     (((iproduct :(num->bool)->(num->int)->int)
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(p :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
              (((num_divides :num->num->bool) (p :num)) (n :num))))
            (p :num)))))))
      (\(p :num).
       (((int_pow :int->num->int)
         ((((COND :bool->int->int->int)
            (((num_divides :num->num->bool) (p :num)) (a :num)))
           ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))
          ((((COND :bool->int->int->int)
             (((?) :(num->bool)->bool)
              (\(x :num).
               (((((==) :num->num->(num->num->bool)->bool)
                  ((((EXP) :num->num->num) (x :num))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (a :num)) ((num_mod :num->num->num->bool) (p :num))))))
            ((int_of_num :num->int)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           ((int_neg :int->int)
            ((int_of_num :num->int)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
        (((index :num->num->num) (p :num)) (n :num)))))))
   ((((COND :bool->int->int->int)
      ((((=) :num->num->bool) (n :num)) ((NUMERAL :num->num) (_0 :num))))
     ((((COND :bool->int->int->int)
        ((((=) :num->num->bool) (a :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((int_of_num :num->int)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
      ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))
    (((iproduct :(num->bool)->(num->int)->int)
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(num->bool)->bool)
         (\(p :num).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
             (((num_divides :num->num->bool) (p :num)) (n :num))))
           (p :num)))))))
     (\(p :num).
      (((int_pow :int->num->int)
        ((jacobi :num#num->int)
         ((((,) :num->num->num#num) (a :num)) (p :num))))
       (((index :num->num->num) (p :num)) (n :num))))))) [sufficient]
  proof
    cases;
    suppose n = 0 [case_hyp];
    qed by ASM_REWRITE_TAC [], case_hyp;
    suppose ~(n = 0) [case_hyp2];
      forall x.
          x IN {p | prime p /\ p divides n}
          ==> (\p.
                   (if p divides a
                    then &0
                    else if exists x. (x EXP 2 == a) (mod p)
                         then &1
                         else -- &1) pow
                   index p n)
              x =
              (\p. jacobi (a,p) pow index p n) x [sufficient3] by (REWRITE_TAC [FORALL_IN_GSPEC] THEN SIMP_TAC [JACOBI_PRIME]), case_hyp2;
      ((((=) :int->int->bool)
        (((iproduct :(num->bool)->(num->int)->int)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                 (((num_divides :num->num->bool) (p :num)) (n :num))))
               (p :num)))))))
         (\(p :num).
          (((int_pow :int->num->int)
            ((((COND :bool->int->int->int)
               (((num_divides :num->num->bool) (p :num)) (a :num)))
              ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))
             ((((COND :bool->int->int->int)
                (((?) :(num->bool)->bool)
                 (\(x :num).
                  (((((==) :num->num->(num->num->bool)->bool)
                     ((((EXP) :num->num->num) (x :num))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (a :num)) ((num_mod :num->num->num->bool) (p :num))))))
               ((int_of_num :num->int)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              ((int_neg :int->int)
               ((int_of_num :num->int)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
           (((index :num->num->num) (p :num)) (n :num))))))
       (((iproduct :(num->bool)->(num->int)->int)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(p :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                (((num_divides :num->num->bool) (p :num)) (n :num))))
              (p :num)))))))
        (\(p :num).
         (((int_pow :int->num->int)
           ((jacobi :num#num->int)
            ((((,) :num->num->num#num) (a :num)) (p :num))))
          (((index :num->num->num) (p :num)) (n :num)))))) [sufficient2] by MATCH_MP_TAC IPRODUCT_EQ, sufficient3;
    qed by ASM_REWRITE_TAC [], case_hyp2, sufficient2;
  end;
qed by GEN_REWRITE_TAC LAND_CONV [jacobi], sufficient;
|miz}));;

let JACOBI_ALT = Miz3_inline.prove
 (`!s a n.
        FINITE s /\
        {p | prime p /\ p divides n} SUBSET s /\
        s SUBSET {p | prime p}
        ==> jacobi(a,n) = iproduct s (\p. jacobi(a,p) pow index p n)`,
  ("@binding:Library/jacobi.ml:83:4:JACOBI_ALT:0", {miz|!(s:num->bool) (a:num) (n:num).
    (FINITE:(num->bool)->bool) (s:num->bool) /\
    {(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)} SUBSET
    (s:num->bool) /\
    (s:num->bool) SUBSET {(p:num) | (prime:num->bool) (p:num)}
    ==> (jacobi:num#num->int) ((a:num),(n:num)) =
        (iproduct:(num->bool)->(num->int)->int) (s:num->bool)
        (\(p:num).
             (int_pow:int->num->int)
             ((jacobi:num#num->int) ((a:num),(p:num)))
             ((index:num->num->num) (p:num) (n:num))) [1]
proof
  let s be num->bool;
  let a n be num;
  (n:num) = 0
  ==> (FINITE:(num->bool)->bool) (s:num->bool) /\
      {(p:num) | (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num)} SUBSET
      (s:num->bool) /\
      (s:num->bool) SUBSET {(p:num) | (prime:num->bool) (p:num)}
  ==> (jacobi:num#num->int) ((a:num),(n:num)) =
      (iproduct:(num->bool)->(num->int)->int) (s:num->bool)
      (\(p:num).
           (int_pow:int->num->int)
           ((jacobi:num#num->int) ((a:num),(p:num)))
           ((index:num->num->num) (p:num) (n:num))) [2]
  proof
    assume (n:num) = 0 [3];
    ~(FINITE:(num->bool)->bool)
     {(p:num) | (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (n:num)} [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GSYM INFINITE; PRIMES_INFINITE; DIVIDES_0]),3;
    (FINITE:(num->bool)->bool)
    {(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)}
    ==> (jacobi:num#num->int) ((a:num),(n:num)) =
        (iproduct:(num->bool)->(num->int)->int) (s:num->bool)
        (\(p:num).
             (int_pow:int->num->int)
             ((jacobi:num#num->int) ((a:num),(p:num)))
             ((index:num->num->num) (p:num) (n:num))) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (TAUT (parse_term "~p ==> p ==> q"))),3,4;
    (FINITE:(num->bool)->bool) (s:num->bool) /\
    {(p:num) | (prime:num->bool) (p:num) /\
               (num_divides:num->num->bool) (p:num) (n:num)} SUBSET
    (s:num->bool)
    ==> (jacobi:num#num->int) ((a:num),(n:num)) =
        (iproduct:(num->bool)->(num->int)->int) (s:num->bool)
        (\(p:num).
             (int_pow:int->num->int)
             ((jacobi:num#num->int) ((a:num),(p:num)))
             ((index:num->num->num) (p:num) (n:num))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP FINITE_SUBSET))),3,5;
    ((FINITE:(num->bool)->bool) (s:num->bool) /\
     {(p:num) | (prime:num->bool) (p:num) /\
                (num_divides:num->num->bool) (p:num) (n:num)} SUBSET
     (s:num->bool)) /\
    (s:num->bool) SUBSET {(p:num) | (prime:num->bool) (p:num)}
    ==> (jacobi:num#num->int) ((a:num),(n:num)) =
        (iproduct:(num->bool)->(num->int)->int) (s:num->bool)
        (\(p:num).
             (int_pow:int->num->int)
             ((jacobi:num#num->int) ((a:num),(p:num)))
             ((index:num->num->num) (p:num) (n:num))) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT1)),3,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONJ_ASSOC]),3,7;
  ~((n:num) = 0)
  ==> (FINITE:(num->bool)->bool) (s:num->bool) /\
      {(p:num) | (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num)} SUBSET
      (s:num->bool) /\
      (s:num->bool) SUBSET {(p:num) | (prime:num->bool) (p:num)}
  ==> (jacobi:num#num->int) ((a:num),(n:num)) =
      (iproduct:(num->bool)->(num->int)->int) (s:num->bool)
      (\(p:num).
           (int_pow:int->num->int)
           ((jacobi:num#num->int) ((a:num),(p:num)))
           ((index:num->num->num) (p:num) (n:num))) [8]
  proof
    assume ~((n:num) = 0) [9];
    (s:num->bool) SUBSET {(p:num) | (prime:num->bool) (p:num)}
    ==> {(p:num) | (prime:num->bool) (p:num) /\
                   (num_divides:num->num->bool) (p:num) (n:num)} SUBSET
        (s:num->bool)
    ==> (FINITE:(num->bool)->bool) (s:num->bool)
    ==> (jacobi:num#num->int) ((a:num),(n:num)) =
        (iproduct:(num->bool)->(num->int)->int) (s:num->bool)
        (\(p:num).
             (int_pow:int->num->int)
             ((jacobi:num#num->int) ((a:num),(p:num)))
             ((index:num->num->num) (p:num) (n:num))) [10]
    proof
      assume (s:num->bool) SUBSET {(p:num) | (prime:num->bool) (p:num)} [11];
      assume {(p:num) | (prime:num->bool) (p:num) /\
                        (num_divides:num->num->bool) (p:num) (n:num)} SUBSET
             (s:num->bool) [12];
      assume (FINITE:(num->bool)->bool) (s:num->bool) [13];
      (!(x:num).
           (x:num) IN (s:num->bool) ==> (prime:num->bool) (x:num))
      ==> (!(x:num).
               (prime:num->bool) (x:num) /\
               (num_divides:num->num->bool) (x:num) (n:num)
               ==> (x:num) IN (s:num->bool))
      ==> (!(x:num).
               (x:num) IN (s:num->bool) /\
               ~((x:num) IN
                 {(p:num) | (prime:num->bool) (p:num) /\
                            (num_divides:num->num->bool) (p:num)
                            (n:num)})
               ==> (int_pow:int->num->int)
                   ((jacobi:num#num->int) ((a:num),(x:num)))
                   ((index:num->num->num) (x:num) (n:num)) =
                   (int_of_num:num->int)1) [14]
      proof
        assume !(x:num).
                   (x:num) IN (s:num->bool)
                   ==> (prime:num->bool) (x:num) [15];
        assume !(x:num).
                 (prime:num->bool) (x:num) /\
                 (num_divides:num->num->bool) (x:num) (n:num)
                 ==> (x:num) IN (s:num->bool) [16];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [IN_ELIM_THM; IMP_CONJ; INDEX_ZERO; INT_POW]),9,13,16,15;
      !(x:num).
          (x:num) IN (s:num->bool) /\
          ~((x:num) IN
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)})
          ==> (int_pow:int->num->int)
              ((jacobi:num#num->int) ((a:num),(x:num)))
              ((index:num->num->num) (x:num) (n:num)) =
              (int_of_num:num->int)1 [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [SUBSET; IN_ELIM_THM])),9,13,12,11,14;
      ((((/\) :bool->bool->bool)
        ((((SUBSET) :(num->bool)->(num->bool)->bool)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((prime :num->bool) (p :num)))
                 (((num_divides :num->num->bool) (p :num)) (n :num))))
               (p :num))))))) (s :num->bool)))
       (((!) :(num->bool)->bool)
        (\(x :num).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num)) (s :num->bool)))
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool)
                      ((prime :num->bool) (p :num)))
                     (((num_divides :num->num->bool) (p :num))
                      (n :num)))) (p :num))))))))))
          ((((=) :int->int->bool)
            ((\(p :num).
              (((int_pow :int->num->int)
                ((jacobi :num#num->int)
                 ((((,) :num->num->num#num) (a :num)) (p :num))))
               (((index :num->num->num) (p :num)) (n :num)))) (x :num)))
           ((int_of_num :num->int)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))) [18]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),9,13,12,11,17;
      (iproduct:(num->bool)->(num->int)->int) (s:num->bool)
      (\(p:num).
           (int_pow:int->num->int)
           ((jacobi:num#num->int) ((a:num),(p:num)))
           ((index:num->num->num) (p:num) (n:num))) =
      (iproduct:(num->bool)->(num->int)->int)
      {(p:num) | (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num)}
      (\(p:num).
           (int_pow:int->num->int)
           ((jacobi:num#num->int) ((a:num),(p:num)))
           ((index:num->num->num) (p:num) (n:num))) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC IPRODUCT_SUPERSET),9,13,12,11,18;
      (iproduct:(num->bool)->(num->int)->int)
      {(p:num) | (prime:num->bool) (p:num) /\
                 (num_divides:num->num->bool) (p:num) (n:num)}
      (\(p:num).
           (int_pow:int->num->int)
           ((jacobi:num#num->int) ((a:num),(p:num)))
           ((index:num->num->num) (p:num) (n:num))) =
      (iproduct:(num->bool)->(num->int)->int) (s:num->bool)
      (\(p:num).
           (int_pow:int->num->int)
           ((jacobi:num#num->int) ((a:num),(p:num)))
           ((index:num->num->num) (p:num) (n:num))) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),9,13,12,11,19;
      (if (n:num) = 0
       then if (a:num) = 1
            then (int_of_num:num->int)1
            else (int_of_num:num->int)0
       else (iproduct:(num->bool)->(num->int)->int)
            {(p:num) | (prime:num->bool) (p:num) /\
                       (num_divides:num->num->bool) (p:num) (n:num)}
            (\(p:num).
                 (int_pow:int->num->int)
                 ((jacobi:num#num->int) ((a:num),(p:num)))
                 ((index:num->num->num) (p:num) (n:num)))) =
      (iproduct:(num->bool)->(num->int)->int) (s:num->bool)
      (\(p:num).
           (int_pow:int->num->int)
           ((jacobi:num#num->int) ((a:num),(p:num)))
           ((index:num->num->num) (p:num) (n:num))) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,12,11,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [JACOBI]),9,13,12,11,21;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),9,10;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,8;
|miz}));;

let JACOBI_EQ_0 = Miz3_inline.prove
 (`!a n. jacobi(a,n) = &0 <=> ~coprime(a,n)`,
  ("@binding:Library/jacobi.ml:101:4:JACOBI_EQ_0:0", {miz|forall a n. jacobi (a,n) = &0 <=> ~coprime (a,n)
proof
  let a n be num;
  (if n = 0
   then if a = 1 then &1 else &0
   else iproduct {p | prime p /\ p divides n}
        (\p. jacobi (a,p) pow index p n)) =
  &0 <=>
  ~coprime (a,n) [sufficient]
  proof
    cases;
    suppose n = 0 [case_hyp];
      (if a = 1 then (&1 :int) else &0) = &0 <=> ~(a = 1) [sufficient2]
      proof
        now [first]
          assume a = 1 [hyp];
          thus (&1 :int) = &0 <=> ~true by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), case_hyp, hyp;
        end;
        (&0 :int) = (&0 :int) <=> ~false [second] by ASM_REWRITE_TAC [];
      qed by COND_CASES_TAC, case_hyp, first, second;
    qed by ASM_REWRITE_TAC [COPRIME_0], case_hyp, sufficient2;
    suppose ~(n = 0) [case_hyp2];
      (exists x.
           x IN {p | prime p /\ p divides n} /\
           jacobi (a,x) pow index x n = &0) <=>
      ~coprime (a,n) [sufficient3]
      proof
        (exists p.
             (prime p /\ p divides n) /\ jacobi (a,p) = &0 /\ ~(index p n = 0)) <=>
        ~coprime (a,n) [sufficient4]
        proof
          (exists p.
               (prime p /\ p divides n) /\ jacobi (a,p) = &0 /\ ~(index p n = 0)) <=>
          (exists p. prime p /\ p divides a /\ p divides n) [sufficient5]
          proof
            (\p. (prime p /\ p divides n) /\ jacobi (a,p) = &0 /\ ~(index p n = 0)) =
            (\p. prime p /\ p divides a /\ p divides n) [sufficient6]
            proof
              forall x.
                  (\p.
                       (prime p /\ p divides n) /\
                       jacobi (a,p) = &0 /\
                       ~(index p n = 0))
                  x <=>
                  (\p. prime p /\ p divides a /\ p divides n) x [sufficient7]
              proof
                now [sufficient8]
                  let p be num;
                  thus (\p. (prime p /\ p divides n) /\ jacobi (a,p) = &0 /\ ~(index p n = 0))
                  p <=>
                  (\p. prime p /\ p divides a /\ p divides n) p
                  proof
                    cases;
                    suppose prime p [case_hyp3];
                      p divides n /\ jacobi (a,p) = &0 /\ ~(index p n = 0) <=>
                      p divides a /\ p divides n [sufficient9]
                      proof
                        cases;
                        suppose p divides n [case_hyp4];
                          jacobi (a,p) = &0 /\ ~(p = 1) <=> p divides a [sufficient10]
                          proof
                            jacobi (a,p) = &0 <=> p divides a [sufficient11]
                            proof
                              (if p divides a
                               then (&0 :int)
                               else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) =
                              (&0 :int) <=>
                              p divides a [sufficient12]
                              proof
                                now [first2]
                                  assume ~(p divides a) [hyp3];
                                  assume exists x. (x EXP 2 == a) (mod p) [hyp4];
                                  thus ~((&1 :int) = &0) by CONV_TAC INT_REDUCE_CONV, case_hyp2, case_hyp3, case_hyp4, hyp3, hyp4;
                                end;
                                now [second2]
                                  assume ~(p divides a) [hyp5];
                                  assume ~(exists x. (x EXP 2 == a) (mod p)) [hyp6];
                                  thus ~(-- (&1 :int) = &0) by CONV_TAC INT_REDUCE_CONV, case_hyp2, case_hyp3, case_hyp4, hyp5, hyp6;
                                end;
                              qed by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [])), case_hyp2, case_hyp3, case_hyp4, first2, second2;
                            qed by ASM_SIMP_TAC [JACOBI_PRIME], case_hyp2, case_hyp3, case_hyp4, sufficient12;
                          qed by ASM_SIMP_TAC [MESON [PRIME_1] (parse_term "prime p ==> ~(p = 1)")], case_hyp2, case_hyp3, case_hyp4, sufficient11;
                        qed by ASM_REWRITE_TAC [INDEX_EQ_0], case_hyp2, case_hyp3, case_hyp4, sufficient10;
                        suppose ~(p divides n) [case_hyp5];
                        qed by ASM_REWRITE_TAC [INDEX_EQ_0], case_hyp5;
                      end;
                    qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp3, sufficient9;
                    suppose ~prime p [case_hyp6];
                    qed by ASM_REWRITE_TAC [], case_hyp6;
                  end;
                end;
              qed by X_GEN_TAC (parse_term "p:num"), case_hyp2, sufficient8;
            qed by GEN_REWRITE_TAC I [FUN_EQ_THM], case_hyp2, sufficient7;
          qed by AP_TERM_TAC, sufficient6;
        qed by REWRITE_TAC [COPRIME_PRIME_EQ; NOT_FORALL_THM], sufficient5;
      qed by REWRITE_TAC [EXISTS_IN_GSPEC; INT_POW_EQ_0], sufficient4;
    qed by ASM_SIMP_TAC [IPRODUCT_EQ_0; FINITE_SPECIAL_DIVISORS], case_hyp2, sufficient3;
  end;
qed by GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [JACOBI], sufficient;
|miz}));;

let JACOBI_ZERO = Miz3_inline.prove
 (`!a b. ~coprime(a,n) ==> jacobi(a,n) = &0`,
  ("@binding:Library/jacobi.ml:118:4:JACOBI_ZERO:0", {miz|parameter n be num;
forall a (b:?200463). ~coprime (a,n) ==> jacobi (a,n) = &0 by REWRITE_TAC [JACOBI_EQ_0];
|miz}));;

let JACOBI_1 = Miz3_inline.prove
 (`(!n. jacobi(1,n) = &1) /\
   (!a. jacobi(a,1) = &1)`,
  ("@binding:Library/jacobi.ml:122:4:JACOBI_1:0", {miz|(forall n. jacobi (1,n) = &1) /\ (forall a. jacobi (a,1) = &1)
proof
  now [first]
    let n be num;
    thus jacobi (1,n) = &1
    proof
      (if n = 0
       then if 1 = 1 then &1 else &0
       else iproduct {p | prime p /\ p divides n}
            (\p. jacobi (1,p) pow index p n)) =
      &1 [sufficient]
      proof
        (if n = 0
         then &1
         else iproduct {p | prime p /\ p divides n}
              (\p. jacobi (1,p) pow index p n)) =
        &1 [sufficient2]
        proof
          (&1 :int) = (&1 :int) [first2] by ASM_REWRITE_TAC [];
          now [second]
            assume ~(n = 0) [hyp2];
            thus iproduct {p | prime p /\ p divides n} (\p. jacobi (1,p) pow index p n) =
            &1
            proof
              forall x.
                  x IN {p | prime p /\ p divides n}
                  ==> (\p. jacobi (1,p) pow index p n) x = &1 [sufficient3]
              proof
                forall p. prime p /\ p divides n ==> jacobi (1,p) pow index p n = &1 [sufficient4]
                proof
                  let p be num;
                  assume prime p /\ p divides n [hyp3];
                  (if p = 1
                   then (&0 :int)
                   else if exists x. (x EXP 2 == 1) (mod p) then &1 else -- &1) pow
                  index p n =
                  &1 [sufficient5]
                  proof
                    (if exists x. (x EXP 2 == 1) (mod p) then (&1 :int) else -- (&1 :int)) pow
                    index p n =
                    (&1 :int) [sufficient6]
                    proof
                      exists x. (x EXP 2 == 1) (mod p) [sufficient7]
                      proof
                        take 1;
                      qed by (CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [CONG_REFL]), hyp2, hyp3;
                    qed by SUBGOAL_THEN (parse_term "?x. (x EXP 2 == 1) (mod p)")
                      (fun th -> REWRITE_TAC [th; INT_POW_ONE]), hyp2, hyp3, sufficient7;
                  qed by ASM_SIMP_TAC [MESON [PRIME_1] (parse_term "prime p ==> ~(p = 1)")], hyp2, hyp3, sufficient6;
                qed by ASM_SIMP_TAC [JACOBI_PRIME; DIVIDES_ONE], hyp2, hyp3, sufficient5;
              qed by REWRITE_TAC [FORALL_IN_GSPEC], sufficient4;
            qed by MATCH_MP_TAC IPRODUCT_EQ_1, sufficient3;
          end;
        qed by COND_CASES_TAC, first2, second;
      qed by CONV_TAC NUM_REDUCE_CONV, sufficient2;
    qed by GEN_REWRITE_TAC LAND_CONV [JACOBI], sufficient;
  end;
  now [second2]
    let a be num;
    thus jacobi (a,1) = &1
    proof
      (if 1 = 0
       then if a = 1 then &1 else &0
       else iproduct {p | prime p /\ p divides 1}
            (\p. jacobi (a,p) pow index p 1)) =
      &1 [sufficient8] by (CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC [INDEX_1; INT_POW; IPRODUCT_ONE]);
    qed by GEN_REWRITE_TAC LAND_CONV [JACOBI], sufficient8;
  end;
qed by REPEAT STRIP_TAC, first, second2;
|miz}));;

let JACOBI_0 = Miz3_inline.prove
 (`(!n. jacobi(0,n) = if n = 1 then &1 else &0) /\
   (!a. jacobi(a,0) = if a = 1 then &1 else &0)`,
  ("@binding:Library/jacobi.ml:139:4:JACOBI_0:0", {miz|(forall n. jacobi (0,n) = (if n = 1 then &1 else &0)) /\
(forall a. jacobi (a,0) = (if a = 1 then &1 else &0))
proof
  now [first]
    let n be num;
    thus jacobi (0,n) = (if n = 1 then &1 else &0)
    proof
      now [first2]
        assume n = 1 [hyp];
        thus jacobi (0,n) = &1 by ASM_REWRITE_TAC [JACOBI_1], hyp;
      end;
      now [second]
        assume ~(n = 1) [hyp2];
        thus jacobi (0,n) = &0 by ASM_REWRITE_TAC [JACOBI_EQ_0; COPRIME_0], hyp2;
      end;
    qed by COND_CASES_TAC, first2, second;
  end;
  now [second2]
    let a be num;
    thus jacobi (a,0) = (if a = 1 then &1 else &0)
    proof
      now [first3]
        assume a = 1 [hyp3];
        thus jacobi (a,0) = &1 by ASM_REWRITE_TAC [JACOBI_1], hyp3;
      end;
      now [second3]
        assume ~(a = 1) [hyp4];
        thus jacobi (a,0) = &0 by ASM_REWRITE_TAC [JACOBI_EQ_0; COPRIME_0], hyp4;
      end;
    qed by COND_CASES_TAC, first3, second3;
  end;
qed by REPEAT STRIP_TAC, first, second2;
|miz}));;

let JACOBI_2_CASES = Miz3_inline.prove
 (`!a. jacobi(a,2) = if ODD a then &1 else &0`,
  ("@binding:Library/jacobi.ml:145:4:JACOBI_2_CASES:0", {miz|forall a. jacobi (a,2) = (if ODD a then &1 else &0)
proof
  let a be num;
  (if EVEN a
   then (&0 :int)
   else if exists x. (x EXP 2 == a) (mod 2) then &1 else -- &1) =
  (if ~EVEN a then &1 else (&0 :int)) [sufficient]
  proof
    cases;
    suppose EVEN a [case_hyp];
    qed by ASM_REWRITE_TAC [CONG_MOD_2], case_hyp;
    suppose ~EVEN a [case_hyp2];
      (if exists x. ~EVEN x then (&1 :int) else -- (&1 :int)) = (&1 :int) [sufficient3] by (REWRITE_TAC [NOT_EVEN] THEN MESON_TAC [ODD]), case_hyp2;
      (if exists x. ~EVEN (x EXP 2) then (&1 :int) else -- (&1 :int)) =
      (&1 :int) [sufficient2] by REWRITE_TAC [EVEN_EXP; ARITH_EQ], sufficient3;
    qed by ASM_REWRITE_TAC [CONG_MOD_2], case_hyp2, sufficient2;
  end;
qed by SIMP_TAC [JACOBI_PRIME; PRIME_2; DIVIDES_2; GSYM NOT_EVEN], sufficient;
|miz}));;

let JACOBI_2 = Miz3_inline.prove
 (`!a. jacobi(a,2) = &(a MOD 2)`,
  ("@binding:Library/jacobi.ml:152:4:JACOBI_2:0", {miz|forall a. jacobi (a,2) = &(a MOD 2)
proof
  let a be num;
  (if ODD a then (&1 :int) else &0) = &(if EVEN a then 0 else 1) [sufficient] by (REWRITE_TAC [GSYM NOT_ODD; COND_SWAP] THEN MESON_TAC []);
qed by REWRITE_TAC [JACOBI_2_CASES; MOD_2_CASES], sufficient;
|miz}));;

let JACOBI_EULER = Miz3_inline.prove
 (`!a p. prime p /\ ~(p = 2)
         ==> (jacobi(a,p) == &a pow ((p - 1) DIV 2)) (mod &p)`,
  ("@binding:Library/jacobi.ml:157:4:JACOBI_EULER:0", {miz|!(a:num) (p:num). (prime p /\ ~(p = 2)
==> (jacobi (a,p) == &a pow ((p - 1) DIV 2)) (mod &p))
proof
  let a p be num;
  assume prime p /\ ~(p = 2) [hyp];
  prime p [part] by MESON_TAC, hyp;
  ~(p = 2) [part2] by MESON_TAC, hyp;
  ((if p divides a
    then (&0 :int)
    else if (a EXP ((p - 1) DIV 2) == 1) (mod p) then &1 else -- &1) ==
   &a pow ((p - 1) DIV 2))
  (mod &p) [sufficient]
  proof
    now [first]
      assume p divides a [hyp2];
      thus ((&0 :int) == &a pow ((p - 1) DIV 2)) (mod &p)
      proof
        ~((p - 1) DIV 2 = 0) [sufficient3] by (FIRST_ASSUM ((o) MP_TAC (MATCH_MP PRIME_GE_2)) THEN ASM_ARITH_TAC), part, part2, hyp2;
        &p divides &a pow ((p - 1) DIV 2) [sufficient2] by ASM_SIMP_TAC [INT_OF_NUM_POW; GSYM num_divides; PRIME_DIVEXP_EQ], part, part2, hyp2, sufficient3;
      qed by REWRITE_TAC
        [INTEGER_RULE (parse_term "(&0:int == a) (mod p) <=> p divides a")], part, part2, hyp2, sufficient2;
    end;
    now [second]
      assume ~(p divides a) [hyp3];
      thus ((if (a EXP ((p - 1) DIV 2) == 1) (mod p)
        then (&1 :int)
        else -- (&1 :int)) ==
       &a pow ((p - 1) DIV 2))
      (mod &p)
      proof
        (a EXP ((p - 1) DIV 2) EXP 2 == 1) (mod p) [first2]
        proof
          (p - 1) DIV 2 * 2 = p - 1 [sufficient7] by (REWRITE_TAC [GSYM DIVIDES_DIV_MULT; DIVIDES_2; EVEN_SUB; ARITH] THEN ASM_MESON_TAC [PRIME_ODD; NOT_EVEN]), part, part2, hyp3;
          (a EXP (p - 1) == 1) (mod p)
          ==> (a EXP ((p - 1) DIV 2 * 2) == 1) (mod p) [sufficient6] by SUBGOAL_THEN (parse_term "(p - 1) DIV 2 * 2 = p - 1")
            (fun th -> REWRITE_TAC [th]), part, part2, hyp3, sufficient7;
          (a EXP (p - 1) == 1) (mod p)
          ==> (a EXP ((p - 1) DIV 2) EXP 2 == 1) (mod p) [sufficient5] by REWRITE_TAC [EXP_EXP], sufficient6;
          (prime p /\ coprime (a,p) ==> (a EXP (p - 1) == 1) (mod p))
          ==> (a EXP ((p - 1) DIV 2) EXP 2 == 1) (mod p) [sufficient4] by ASM_SIMP_TAC [ONCE_REWRITE_RULE [COPRIME_SYM] PRIME_COPRIME_EQ], part, part2, hyp3, sufficient5;
        qed by MP_TAC (SPECL [parse_term "a:num"; parse_term "p:num"] FERMAT_LITTLE_PRIME), part, part2, hyp3, sufficient4;
        (a EXP ((p - 1) DIV 2) EXP 2 == 1) (mod p)
        ==> ((if (a EXP ((p - 1) DIV 2) == 1) (mod p)
              then (&1 :int)
              else -- (&1 :int)) ==
             &a pow ((p - 1) DIV 2))
            (mod &p) [second2]
        proof
          (prime p /\ ~(p = 2)
           ==> ((a EXP ((p - 1) DIV 2) EXP 2 == 1) (mod (p EXP 1)) <=>
                (a EXP ((p - 1) DIV 2) == 1) (mod (p EXP 1)) \/
                (a EXP ((p - 1) DIV 2) == p EXP 1 - 1) (mod (p EXP 1))))
          ==> (a EXP ((p - 1) DIV 2) EXP 2 == 1) (mod p)
          ==> ((if (a EXP ((p - 1) DIV 2) == 1) (mod p)
                then (&1 :int)
                else -- (&1 :int)) ==
               &a pow ((p - 1) DIV 2))
              (mod &p) [sufficient8]
          proof
            ((a EXP ((p - 1) DIV 2) EXP 2 == 1) (mod p) <=>
             (a EXP ((p - 1) DIV 2) == 1) (mod p) \/
             (a EXP ((p - 1) DIV 2) == p - 1) (mod p))
            ==> (a EXP ((p - 1) DIV 2) EXP 2 == 1) (mod p)
            ==> ((if (a EXP ((p - 1) DIV 2) == 1) (mod p)
                  then (&1 :int)
                  else -- (&1 :int)) ==
                 &a pow ((p - 1) DIV 2))
                (mod &p) [sufficient9]
            proof
              (a EXP ((p - 1) DIV 2) == 1) (mod p) \/
              (a EXP ((p - 1) DIV 2) == p - 1) (mod p)
              ==> ((if (a EXP ((p - 1) DIV 2) == 1) (mod p)
                    then (&1 :int)
                    else -- (&1 :int)) ==
                   &a pow ((p - 1) DIV 2))
                  (mod &p) [sufficient10]
              proof
                cases;
                suppose (a EXP ((p - 1) DIV 2) == 1) (mod p) [case_hyp];
                  ((&1 :int) == &a pow ((p - 1) DIV 2)) (mod &p) [sufficient11] by (REWRITE_TAC [GSYM num_congruent; INT_OF_NUM_POW] THEN ASM_MESON_TAC [CONG_SYM]), part, part2, hyp3, case_hyp;
                qed by ASM_REWRITE_TAC [], part, part2, hyp3, case_hyp, sufficient11;
                suppose ~(a EXP ((p - 1) DIV 2) == 1) (mod p) [case_hyp2];
                  ((((==>) :bool->bool->bool)
                    (((((==) :int->int->(int->int->bool)->bool)
                       (((int_pow :int->num->int) ((int_of_num :num->int) (a :num)))
                        ((((DIV) :num->num->num)
                          ((((-) :num->num->num) (p :num))
                           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                      ((int_of_num :num->int)
                       ((((-) :num->num->num) (p :num))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((int_mod :int->int->int->bool) ((int_of_num :num->int) (p :num)))))
                   (((((==) :int->int->(int->int->bool)->bool)
                      ((int_neg :int->int)
                       ((int_of_num :num->int)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((int_pow :int->num->int) ((int_of_num :num->int) (a :num)))
                      ((((DIV) :num->num->num)
                        ((((-) :num->num->num) (p :num))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    ((int_mod :int->int->int->bool) ((int_of_num :num->int) (p :num))))) [sufficient13] by (ASM_SIMP_TAC [GSYM INT_OF_NUM_SUB; LE_1; PRIME_IMP_NZ] THEN CONV_TAC INTEGER_RULE), part, part2, hyp3, case_hyp2;
                  (a EXP ((p - 1) DIV 2) == p - 1) (mod p)
                  ==> (-- (&1 :int) == &a pow ((p - 1) DIV 2)) (mod &p) [sufficient12] by REWRITE_TAC [num_congruent; GSYM INT_OF_NUM_POW], sufficient13;
                qed by ASM_REWRITE_TAC [], part, part2, hyp3, case_hyp2, sufficient12;
              end;
            qed by DISCH_THEN SUBST1_TAC, part, part2, hyp3, sufficient10;
          qed by ASM_REWRITE_TAC [EXP_1], part, part2, hyp3, sufficient9;
        qed by MP_TAC
          (SPECL
             [parse_term "p:num"; parse_term "1"; parse_term "a EXP ((p - 1) DIV 2)"]
             CONG_SQUARE_1_PRIME_POWER), part, part2, hyp3, sufficient8;
      qed by SUBGOAL_THEN (parse_term "((a EXP ((p - 1) DIV 2)) EXP 2 == 1) (mod p)")
        MP_TAC, part, part2, hyp3, first2, second2;
    end;
  qed by COND_CASES_TAC, part, part2, first, second;
qed by ASM_SIMP_TAC [EULER_CRITERION; JACOBI_PRIME], part, part2, sufficient;
|miz}));;

let JACOBI_EULER_ALT = Miz3_inline.prove
 (`!a p. prime p
         ==> (jacobi(a,p) == &a pow (if p = 2 then 1 else (p - 1) DIV 2))
             (mod &p)`,
  ("@binding:Library/jacobi.ml:185:4:JACOBI_EULER_ALT:0", {miz|!(a:num) (p:num). (prime p
==> (jacobi (a,p) == &a pow (if p = 2 then 1 else (p - 1) DIV 2))
    (mod &p))
proof
  let a p be num;
  now [first]
    assume p = 2 [hyp];
    thus prime p ==> (jacobi (a,p) == &a pow 1) (mod &p)
    proof
      prime 2 ==> (jacobi (a,2) == &a pow 1) (mod &2) [sufficient]
      proof
        (jacobi (a,2) == &a pow 1) (mod &2) [sufficient2]
        proof
          ((if ODD a then (&1 :int) else &0) == &a) (mod &2) [sufficient3]
          proof
            now [first2]
              assume ODD a [hyp2];
              thus ((&1 :int) == &a) (mod &2) by (ASM_REWRITE_TAC [GSYM num_congruent; CONG_MOD_2_ALT] THEN CONV_TAC NUM_REDUCE_CONV), hyp, hyp2;
            end;
            now [second]
              assume ~ODD a [hyp3];
              thus ((&0 :int) == &a) (mod &2) by (ASM_REWRITE_TAC [GSYM num_congruent; CONG_MOD_2_ALT] THEN CONV_TAC NUM_REDUCE_CONV), hyp, hyp3;
            end;
          qed by COND_CASES_TAC, hyp, first2, second;
        qed by ASM_REWRITE_TAC [INT_POW_1; JACOBI_2_CASES], hyp, sufficient3;
      qed by DISCH_THEN (K ALL_TAC), hyp, sufficient2;
    qed by ASM_SIMP_TAC [JACOBI_EULER], hyp, sufficient;
  end;
  now [second2]
    assume ~(p = 2) [hyp4];
    thus prime p ==> (jacobi (a,p) == &a pow ((p - 1) DIV 2)) (mod &p) by ASM_SIMP_TAC [JACOBI_EULER], hyp4;
  end;
qed by COND_CASES_TAC, first, second2;
|miz}));;

let JACOBI_RMUL = Miz3_inline.prove
 (`!a m n. jacobi(a,m * n) = jacobi(a,m) * jacobi(a,n)`,
  ("@binding:Library/jacobi.ml:194:4:JACOBI_RMUL:0", {miz|forall a m n. jacobi (a,m * n) = jacobi (a,m) * jacobi (a,n)
proof
  let a m n be num;
  cases;
  suppose a = 1 [case_hyp];
  qed by ASM_REWRITE_TAC [JACOBI_1; INT_MUL_LID], case_hyp;
  suppose ~(a = 1) [case_hyp2];
    cases;
    suppose m = 0 [case_hyp3];
    qed by ASM_REWRITE_TAC [MULT_CLAUSES; JACOBI_0; INT_MUL_LZERO], case_hyp2, case_hyp3;
    suppose ~(m = 0) [case_hyp4];
      cases;
      suppose n = 0 [case_hyp5];
      qed by ASM_REWRITE_TAC [MULT_CLAUSES; JACOBI_0; INT_MUL_RZERO], case_hyp2, case_hyp5;
      suppose ~(n = 0) [case_hyp6];
        forall x.
            x IN {p | prime p /\ p divides m * n}
            ==> (\p. jacobi (a,p) pow index p (m * n)) x =
                (\x. jacobi (a,x) pow index x m * jacobi (a,x) pow index x n) x [sufficient9] by (REWRITE_TAC [FORALL_IN_GSPEC; GSYM INT_POW_ADD] THEN ASM_SIMP_TAC [INDEX_MUL]), case_hyp2, case_hyp4, case_hyp6;
        ((((=) :int->int->bool)
          (((iproduct :(num->bool)->(num->int)->int)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                   (((num_divides :num->num->bool) (p :num))
                    ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
           (\(p :num).
            (((int_pow :int->num->int)
              ((jacobi :num#num->int)
               ((((,) :num->num->num#num) (a :num)) (p :num))))
             (((index :num->num->num) (p :num))
              ((((*) :num->num->num) (m :num)) (n :num)))))))
         (((iproduct :(num->bool)->(num->int)->int)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(p :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                  (((num_divides :num->num->bool) (p :num))
                   ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
          (\(x :num).
           (((int_mul :int->int->int)
             (((int_pow :int->num->int)
               ((jacobi :num#num->int)
                ((((,) :num->num->num#num) (a :num)) (x :num))))
              (((index :num->num->num) (x :num)) (m :num))))
            (((int_pow :int->num->int)
              ((jacobi :num#num->int)
               ((((,) :num->num->num#num) (a :num)) (x :num))))
             (((index :num->num->num) (x :num)) (n :num))))))) [sufficient8] by MATCH_MP_TAC IPRODUCT_EQ, sufficient9;
        ((((=) :int->int->bool)
          (((iproduct :(num->bool)->(num->int)->int)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                   (((num_divides :num->num->bool) (p :num))
                    ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
           (\(p :num).
            (((int_pow :int->num->int)
              ((jacobi :num#num->int)
               ((((,) :num->num->num#num) (a :num)) (p :num))))
             (((index :num->num->num) (p :num))
              ((((*) :num->num->num) (m :num)) (n :num)))))))
         (((int_mul :int->int->int)
           (((iproduct :(num->bool)->(num->int)->int)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                    (((num_divides :num->num->bool) (p :num))
                     ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
            (\(p :num).
             (((int_pow :int->num->int)
               ((jacobi :num#num->int)
                ((((,) :num->num->num#num) (a :num)) (p :num))))
              (((index :num->num->num) (p :num)) (m :num))))))
          (((iproduct :(num->bool)->(num->int)->int)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                   (((num_divides :num->num->bool) (p :num))
                    ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
           (\(p :num).
            (((int_pow :int->num->int)
              ((jacobi :num#num->int)
               ((((,) :num->num->num#num) (a :num)) (p :num))))
             (((index :num->num->num) (p :num)) (n :num))))))) [sufficient7] by ASM_SIMP_TAC [GSYM IPRODUCT_MUL; FINITE_SPECIAL_DIVISORS; MULT_EQ_0], case_hyp2, case_hyp4, case_hyp6, sufficient8;
        ((((=) :int->int->bool)
          ((((COND :bool->int->int->int)
             ((((=) :num->num->bool)
               ((((*) :num->num->num) (m :num)) (n :num)))
              ((NUMERAL :num->num) (_0 :num))))
            ((((COND :bool->int->int->int)
               ((((=) :num->num->bool) (a :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              ((int_of_num :num->int)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))
           (((iproduct :(num->bool)->(num->int)->int)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                    (((num_divides :num->num->bool) (p :num))
                     ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
            (\(p :num).
             (((int_pow :int->num->int)
               ((jacobi :num#num->int)
                ((((,) :num->num->num#num) (a :num)) (p :num))))
              (((index :num->num->num) (p :num))
               ((((*) :num->num->num) (m :num)) (n :num))))))))
         (((int_mul :int->int->int)
           (((iproduct :(num->bool)->(num->int)->int)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                    (((num_divides :num->num->bool) (p :num))
                     ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
            (\(p :num).
             (((int_pow :int->num->int)
               ((jacobi :num#num->int)
                ((((,) :num->num->num#num) (a :num)) (p :num))))
              (((index :num->num->num) (p :num)) (m :num))))))
          (((iproduct :(num->bool)->(num->int)->int)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                   (((num_divides :num->num->bool) (p :num))
                    ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
           (\(p :num).
            (((int_pow :int->num->int)
              ((jacobi :num#num->int)
               ((((,) :num->num->num#num) (a :num)) (p :num))))
             (((index :num->num->num) (p :num)) (n :num))))))) [sufficient6] by ASM_REWRITE_TAC [MULT_EQ_0], case_hyp2, case_hyp4, case_hyp6, sufficient7;
        ((((=) :int->int->bool)
          ((jacobi :num#num->int)
           ((((,) :num->num->num#num) (a :num))
            ((((*) :num->num->num) (m :num)) (n :num)))))
         (((int_mul :int->int->int)
           (((iproduct :(num->bool)->(num->int)->int)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                    (((num_divides :num->num->bool) (p :num))
                     ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
            (\(p :num).
             (((int_pow :int->num->int)
               ((jacobi :num#num->int)
                ((((,) :num->num->num#num) (a :num)) (p :num))))
              (((index :num->num->num) (p :num)) (m :num))))))
          (((iproduct :(num->bool)->(num->int)->int)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                   (((num_divides :num->num->bool) (p :num))
                    ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
           (\(p :num).
            (((int_pow :int->num->int)
              ((jacobi :num#num->int)
               ((((,) :num->num->num#num) (a :num)) (p :num))))
             (((index :num->num->num) (p :num)) (n :num))))))) [sufficient5] by GEN_REWRITE_TAC LAND_CONV [JACOBI], case_hyp2, case_hyp4, case_hyp6, sufficient6;
        ((((==>) :bool->bool->bool)
          ((((=) :int->int->bool)
            ((jacobi :num#num->int)
             ((((,) :num->num->num#num) (a :num)) (n :num))))
           (((iproduct :(num->bool)->(num->int)->int)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                    (((num_divides :num->num->bool) (p :num))
                     ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
            (\(p :num).
             (((int_pow :int->num->int)
               ((jacobi :num#num->int)
                ((((,) :num->num->num#num) (a :num)) (p :num))))
              (((index :num->num->num) (p :num)) (n :num)))))))
         ((((==>) :bool->bool->bool)
           ((((=) :int->int->bool)
             ((jacobi :num#num->int)
              ((((,) :num->num->num#num) (a :num)) (m :num))))
            (((iproduct :(num->bool)->(num->int)->int)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                     (((num_divides :num->num->bool) (p :num))
                      ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
             (\(p :num).
              (((int_pow :int->num->int)
                ((jacobi :num#num->int)
                 ((((,) :num->num->num#num) (a :num)) (p :num))))
               (((index :num->num->num) (p :num)) (m :num)))))))
          ((((=) :int->int->bool)
            ((jacobi :num#num->int)
             ((((,) :num->num->num#num) (a :num))
              ((((*) :num->num->num) (m :num)) (n :num)))))
           (((int_mul :int->int->int)
             (((iproduct :(num->bool)->(num->int)->int)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
              (\(p :num).
               (((int_pow :int->num->int)
                 ((jacobi :num#num->int)
                  ((((,) :num->num->num#num) (a :num)) (p :num))))
                (((index :num->num->num) (p :num)) (m :num))))))
            (((iproduct :(num->bool)->(num->int)->int)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                     (((num_divides :num->num->bool) (p :num))
                      ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
             (\(p :num).
              (((int_pow :int->num->int)
                ((jacobi :num#num->int)
                 ((((,) :num->num->num#num) (a :num)) (p :num))))
               (((index :num->num->num) (p :num)) (n :num))))))))) [sufficient4] by REPEAT (DISCH_THEN SUBST1_TAC), case_hyp2, case_hyp4, case_hyp6, sufficient5;
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(num->bool)->(num->bool)->bool)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num)) (n :num))))
                     (p :num)))))))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       ((((*) :num->num->num) (m :num)) (n :num))))) (p :num))))))))
             ((((SUBSET) :(num->bool)->(num->bool)->bool)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((prime :num->bool) (p :num))) (p :num)))))))))
           ((((=) :int->int->bool)
             ((jacobi :num#num->int)
              ((((,) :num->num->num#num) (a :num)) (n :num))))
            (((iproduct :(num->bool)->(num->int)->int)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                     (((num_divides :num->num->bool) (p :num))
                      ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
             (\(p :num).
              (((int_pow :int->num->int)
                ((jacobi :num#num->int)
                 ((((,) :num->num->num#num) (a :num)) (p :num))))
               (((index :num->num->num) (p :num)) (n :num))))))))
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :(num->bool)->(num->bool)->bool)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num)) (m :num))))
                      (p :num)))))))
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        ((((*) :num->num->num) (m :num)) (n :num))))) (p :num))))))))
              ((((SUBSET) :(num->bool)->(num->bool)->bool)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((prime :num->bool) (p :num))) (p :num)))))))))
            ((((=) :int->int->bool)
              ((jacobi :num#num->int)
               ((((,) :num->num->num#num) (a :num)) (m :num))))
             (((iproduct :(num->bool)->(num->int)->int)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
              (\(p :num).
               (((int_pow :int->num->int)
                 ((jacobi :num#num->int)
                  ((((,) :num->num->num#num) (a :num)) (p :num))))
                (((index :num->num->num) (p :num)) (m :num))))))))
          ((((=) :int->int->bool)
            ((jacobi :num#num->int)
             ((((,) :num->num->num#num) (a :num))
              ((((*) :num->num->num) (m :num)) (n :num)))))
           (((int_mul :int->int->int)
             ((jacobi :num#num->int)
              ((((,) :num->num->num#num) (a :num)) (m :num))))
            ((jacobi :num#num->int)
             ((((,) :num->num->num#num) (a :num)) (n :num))))))) [sufficient3] by SIMP_TAC [SUBSET; IN_ELIM_THM; DIVIDES_LMUL; DIVIDES_RMUL], case_hyp2, case_hyp4, case_hyp6, sufficient4;
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((FINITE :(num->bool)->bool)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       ((((*) :num->num->num) (m :num)) (n :num))))) (p :num))))))))
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :(num->bool)->(num->bool)->bool)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num)) (n :num))))
                      (p :num)))))))
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        ((((*) :num->num->num) (m :num)) (n :num))))) (p :num))))))))
              ((((SUBSET) :(num->bool)->(num->bool)->bool)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((prime :num->bool) (p :num))) (p :num))))))))))
           ((((=) :int->int->bool)
             ((jacobi :num#num->int)
              ((((,) :num->num->num#num) (a :num)) (n :num))))
            (((iproduct :(num->bool)->(num->int)->int)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                     (((num_divides :num->num->bool) (p :num))
                      ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
             (\(p :num).
              (((int_pow :int->num->int)
                ((jacobi :num#num->int)
                 ((((,) :num->num->num#num) (a :num)) (p :num))))
               (((index :num->num->num) (p :num)) (n :num))))))))
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((FINITE :(num->bool)->bool)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        ((((*) :num->num->num) (m :num)) (n :num))))) (p :num))))))))
              ((((/\) :bool->bool->bool)
                ((((SUBSET) :(num->bool)->(num->bool)->bool)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((prime :num->bool) (p :num)))
                         (((num_divides :num->num->bool) (p :num)) (m :num))))
                       (p :num)))))))
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num))
                         ((((*) :num->num->num) (m :num)) (n :num)))))
                      (p :num))))))))
               ((((SUBSET) :(num->bool)->(num->bool)->bool)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num))
                         ((((*) :num->num->num) (m :num)) (n :num)))))
                      (p :num)))))))
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((prime :num->bool) (p :num))) (p :num))))))))))
            ((((=) :int->int->bool)
              ((jacobi :num#num->int)
               ((((,) :num->num->num#num) (a :num)) (m :num))))
             (((iproduct :(num->bool)->(num->int)->int)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                      (((num_divides :num->num->bool) (p :num))
                       ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
              (\(p :num).
               (((int_pow :int->num->int)
                 ((jacobi :num#num->int)
                  ((((,) :num->num->num#num) (a :num)) (p :num))))
                (((index :num->num->num) (p :num)) (m :num))))))))
          ((((=) :int->int->bool)
            ((jacobi :num#num->int)
             ((((,) :num->num->num#num) (a :num))
              ((((*) :num->num->num) (m :num)) (n :num)))))
           (((int_mul :int->int->int)
             ((jacobi :num#num->int)
              ((((,) :num->num->num#num) (a :num)) (m :num))))
            ((jacobi :num#num->int)
             ((((,) :num->num->num#num) (a :num)) (n :num))))))) [sufficient2] by ASM_SIMP_TAC [FINITE_SPECIAL_DIVISORS; MULT_EQ_0], case_hyp2, case_hyp4, case_hyp6, sufficient3;
        ((((==>) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(n' :num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((FINITE :(num->bool)->bool)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((/\) :bool->bool->bool)
                         ((prime :num->bool) (p :num)))
                        (((num_divides :num->num->bool) (p :num))
                         ((((*) :num->num->num) (m :num)) (n :num)))))
                      (p :num))))))))
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :(num->bool)->(num->bool)->bool)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(p :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((prime :num->bool) (p :num)))
                          (((num_divides :num->num->bool) (p :num)) (n' :num))))
                        (p :num)))))))
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((prime :num->bool) (p :num)))
                         (((num_divides :num->num->bool) (p :num))
                          ((((*) :num->num->num) (m :num)) (n :num)))))
                       (p :num))))))))
                ((((SUBSET) :(num->bool)->(num->bool)->bool)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((prime :num->bool) (p :num)))
                         (((num_divides :num->num->bool) (p :num))
                          ((((*) :num->num->num) (m :num)) (n :num)))))
                       (p :num)))))))
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((prime :num->bool) (p :num))) (p :num))))))))))
             ((((=) :int->int->bool)
               ((jacobi :num#num->int)
                ((((,) :num->num->num#num) (a :num)) (n' :num))))
              (((iproduct :(num->bool)->(num->int)->int)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                       (((num_divides :num->num->bool) (p :num))
                        ((((*) :num->num->num) (m :num)) (n :num))))) (p :num)))))))
               (\(p :num).
                (((int_pow :int->num->int)
                  ((jacobi :num#num->int)
                   ((((,) :num->num->num#num) (a :num)) (p :num))))
                 (((index :num->num->num) (p :num)) (n' :num))))))))))
         ((((=) :int->int->bool)
           ((jacobi :num#num->int)
            ((((,) :num->num->num#num) (a :num))
             ((((*) :num->num->num) (m :num)) (n :num)))))
          (((int_mul :int->int->int)
            ((jacobi :num#num->int)
             ((((,) :num->num->num#num) (a :num)) (m :num))))
           ((jacobi :num#num->int)
            ((((,) :num->num->num#num) (a :num)) (n :num)))))) [sufficient] by DISCH_THEN
          (fun th ->
             then_ (MP_TAC (SPEC (parse_term "m:num") th))
               (MP_TAC (SPEC (parse_term "n:num") th))), case_hyp2, case_hyp4, case_hyp6, sufficient2;
      qed by MP_TAC
        (SPECL [parse_term "{p | prime p /\\ p divides m * n}"; parse_term "a:num"]
           JACOBI_ALT), case_hyp2, case_hyp4, case_hyp6, sufficient;
    end;
  end;
end;
|miz}));;

let JACOBI_LMUL = Miz3_inline.prove
 (`!a b n. jacobi(a * b,n) = jacobi(a,n) * jacobi(b,n)`,
  ("@binding:Library/jacobi.ml:215:4:JACOBI_LMUL:0", {miz|forall a b n. jacobi (a * b,n) = jacobi (a,n) * jacobi (b,n)
proof
  let a b n be num;
  cases;
  suppose n = 0 [case_hyp];
    (if a = 1 /\ b = 1 then (&1 :int) else &0) =
    (if a = 1 then (&1 :int) else &0) * (if b = 1 then (&1 :int) else &0) [sufficient]
    proof
      cases;
      suppose a = 1 [case_hyp2];
        cases;
        suppose b = 1 [case_hyp3];
        qed by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), case_hyp, case_hyp2, case_hyp3;
        suppose ~(b = 1) [case_hyp4];
        qed by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), case_hyp, case_hyp2, case_hyp4;
      end;
      suppose ~(a = 1) [case_hyp5];
        cases;
        suppose b = 1 [case_hyp6];
        qed by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), case_hyp, case_hyp5, case_hyp6;
        suppose ~(b = 1) [case_hyp7];
        qed by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), case_hyp, case_hyp5, case_hyp7;
      end;
    end;
  qed by ASM_REWRITE_TAC [JACOBI_0; MULT_EQ_1], case_hyp, sufficient;
  suppose ~(n = 0) [case_hyp8];
    ((((=) :int->int->bool)
      ((((COND :bool->int->int->int)
         ((((=) :num->num->bool) (n :num)) ((NUMERAL :num->num) (_0 :num))))
        ((((COND :bool->int->int->int)
           ((((=) :num->num->bool)
             ((((*) :num->num->num) (a :num)) (b :num)))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((int_of_num :num->int)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))
       (((iproduct :(num->bool)->(num->int)->int)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(p :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                (((num_divides :num->num->bool) (p :num)) (n :num))))
              (p :num)))))))
        (\(p :num).
         (((int_pow :int->num->int)
           ((jacobi :num#num->int)
            ((((,) :num->num->num#num)
              ((((*) :num->num->num) (a :num)) (b :num))) (p :num))))
          (((index :num->num->num) (p :num)) (n :num)))))))
     (((int_mul :int->int->int)
       ((((COND :bool->int->int->int)
          ((((=) :num->num->bool) (n :num))
           ((NUMERAL :num->num) (_0 :num))))
         ((((COND :bool->int->int->int)
            ((((=) :num->num->bool) (a :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           ((int_of_num :num->int)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))
        (((iproduct :(num->bool)->(num->int)->int)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                 (((num_divides :num->num->bool) (p :num)) (n :num))))
               (p :num)))))))
         (\(p :num).
          (((int_pow :int->num->int)
            ((jacobi :num#num->int)
             ((((,) :num->num->num#num) (a :num)) (p :num))))
           (((index :num->num->num) (p :num)) (n :num)))))))
      ((((COND :bool->int->int->int)
         ((((=) :num->num->bool) (n :num)) ((NUMERAL :num->num) (_0 :num))))
        ((((COND :bool->int->int->int)
           ((((=) :num->num->bool) (b :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((int_of_num :num->int)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))
       (((iproduct :(num->bool)->(num->int)->int)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(p :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                (((num_divides :num->num->bool) (p :num)) (n :num))))
              (p :num)))))))
        (\(p :num).
         (((int_pow :int->num->int)
           ((jacobi :num#num->int)
            ((((,) :num->num->num#num) (b :num)) (p :num))))
          (((index :num->num->num) (p :num)) (n :num)))))))) [sufficient2]
    proof
      ((((=) :int->int->bool)
        (((iproduct :(num->bool)->(num->int)->int)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                 (((num_divides :num->num->bool) (p :num)) (n :num))))
               (p :num)))))))
         (\(p :num).
          (((int_pow :int->num->int)
            ((jacobi :num#num->int)
             ((((,) :num->num->num#num)
               ((((*) :num->num->num) (a :num)) (b :num))) (p :num))))
           (((index :num->num->num) (p :num)) (n :num))))))
       (((int_mul :int->int->int)
         (((iproduct :(num->bool)->(num->int)->int)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(p :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                  (((num_divides :num->num->bool) (p :num)) (n :num))))
                (p :num)))))))
          (\(p :num).
           (((int_pow :int->num->int)
             ((jacobi :num#num->int)
              ((((,) :num->num->num#num) (a :num)) (p :num))))
            (((index :num->num->num) (p :num)) (n :num))))))
        (((iproduct :(num->bool)->(num->int)->int)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                 (((num_divides :num->num->bool) (p :num)) (n :num))))
               (p :num)))))))
         (\(p :num).
          (((int_pow :int->num->int)
            ((jacobi :num#num->int)
             ((((,) :num->num->num#num) (b :num)) (p :num))))
           (((index :num->num->num) (p :num)) (n :num))))))) [sufficient3]
      proof
        ((((=) :int->int->bool)
          (((iproduct :(num->bool)->(num->int)->int)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                   (((num_divides :num->num->bool) (p :num)) (n :num))))
                 (p :num)))))))
           (\(p :num).
            (((int_pow :int->num->int)
              ((jacobi :num#num->int)
               ((((,) :num->num->num#num)
                 ((((*) :num->num->num) (a :num)) (b :num))) (p :num))))
             (((index :num->num->num) (p :num)) (n :num))))))
         (((iproduct :(num->bool)->(num->int)->int)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(p :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
                  (((num_divides :num->num->bool) (p :num)) (n :num))))
                (p :num)))))))
          (\(x :num).
           (((int_mul :int->int->int)
             (((int_pow :int->num->int)
               ((jacobi :num#num->int)
                ((((,) :num->num->num#num) (a :num)) (x :num))))
              (((index :num->num->num) (x :num)) (n :num))))
            (((int_pow :int->num->int)
              ((jacobi :num#num->int)
               ((((,) :num->num->num#num) (b :num)) (x :num))))
             (((index :num->num->num) (x :num)) (n :num))))))) [sufficient4]
        proof
          forall x.
              x IN {p | prime p /\ p divides n}
              ==> (\p. jacobi (a * b,p) pow index p n) x =
                  (\x. jacobi (a,x) pow index x n * jacobi (b,x) pow index x n) x [sufficient5]
          proof
            forall p.
                prime p /\ p divides n
                ==> jacobi (a * b,p) pow index p n =
                    (jacobi (a,p) * jacobi (b,p)) pow index p n [sufficient6]
            proof
              forall p.
                  prime p /\ p divides n
                  ==> jacobi (a * b,p) pow index p n =
                      (jacobi (a,p) * jacobi (b,p)) pow index p n [sufficient7]
              proof
                let p be num;
                now [sufficient8]
                  assume prime p [hyp];
                  thus jacobi (a * b,p) pow index p n =
                  (jacobi (a,p) * jacobi (b,p)) pow index p n
                  proof
                    (pow) (jacobi (a * b,p)) = (pow) (jacobi (a,p) * jacobi (b,p)) [sufficient9]
                    proof
                      jacobi (a * b,p) = jacobi (a,p) * jacobi (b,p) [sufficient10]
                      proof
                        cases;
                        suppose p = 2 [case_hyp9];
                          (if ODD a /\ ODD b then (&1 :int) else &0) =
                          (if ODD a then (&1 :int) else &0) * (if ODD b then (&1 :int) else &0) [sufficient11]
                          proof
                            cases;
                            suppose ODD a [case_hyp10];
                              cases;
                              suppose ODD b [case_hyp11];
                              qed by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp, case_hyp9, case_hyp10, case_hyp11;
                              suppose ~ODD b [case_hyp12];
                              qed by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp, case_hyp9, case_hyp10, case_hyp12;
                            end;
                            suppose ~ODD a [case_hyp13];
                              cases;
                              suppose ODD b [case_hyp14];
                              qed by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp, case_hyp9, case_hyp13, case_hyp14;
                              suppose ~ODD b [case_hyp15];
                              qed by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp, case_hyp9, case_hyp13, case_hyp15;
                            end;
                          end;
                        qed by ASM_REWRITE_TAC [JACOBI_2_CASES; ODD_MULT], hyp, case_hyp9, sufficient11;
                        suppose ~(p = 2) [case_hyp16];
                          exists n.
                              abs (jacobi (a * b,p) - jacobi (a,p) * jacobi (b,p)) < n /\
                              (jacobi (a * b,p) == jacobi (a,p) * jacobi (b,p)) (mod n) [sufficient12]
                          proof
                            take (&p :int);
                            thus abs (jacobi (a * b,p) - jacobi (a,p) * jacobi (b,p)) < &p
                            proof
                              abs (jacobi (a * b,p)) <= &1 /\
                              abs (jacobi (a,p) * jacobi (b,p)) <= &1 /\
                              (&3 :int) <= &p [sufficient18]
                              proof
                                abs (jacobi (a,p) * jacobi (b,p)) <= &1 /\ 3 <= p [sufficient19]
                                proof
                                  thus abs (jacobi (a,p) * jacobi (b,p)) <= &1
                                  proof
                                    &0 <= abs (jacobi (a,p)) /\
                                    abs (jacobi (a,p)) <= &1 /\
                                    &0 <= abs (jacobi (b,p)) /\
                                    abs (jacobi (b,p)) <= &1 [sufficient22] by REWRITE_TAC [JACOBI_BOUND; INT_ABS_POS];
                                    abs (jacobi (a,p)) * abs (jacobi (b,p)) <= &1 * &1 [sufficient21] by MATCH_MP_TAC INT_LE_MUL2, sufficient22;
                                    abs (jacobi (a,p) * jacobi (b,p)) <= &1 * &1 [sufficient20] by REWRITE_TAC [INT_ABS_MUL], sufficient21;
                                  qed by GEN_REWRITE_TAC RAND_CONV [GSYM INT_MUL_LID], hyp, case_hyp16, sufficient20;
                                  thus 3 <= p by ASM_MESON_TAC [ODD_PRIME; PRIME_ODD], hyp, case_hyp16;
                                end;
                              qed by REWRITE_TAC [INT_OF_NUM_LE; JACOBI_BOUND], sufficient19;
                            qed by MATCH_MP_TAC
                              (INT_ARITH
                                 (parse_term
                                    "abs(x:int) <= &1 /\\ abs(y) <= &1 /\\ &3 <= p ==> abs(x - y) < p")), hyp, case_hyp16, sufficient18;
                            thus (jacobi (a * b,p) == jacobi (a,p) * jacobi (b,p)) (mod &p)
                            proof
                              (((((==) :int->int->(int->int->bool)->bool)
                                 (((int_mul :int->int->int)
                                   (((int_pow :int->num->int) ((int_of_num :num->int) (a :num)))
                                    ((((DIV) :num->num->num)
                                      ((((-) :num->num->num) (p :num))
                                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                                     ((NUMERAL :num->num)
                                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                                  (((int_pow :int->num->int) ((int_of_num :num->int) (b :num)))
                                   ((((DIV) :num->num->num)
                                     ((((-) :num->num->num) (p :num))
                                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                                    ((NUMERAL :num->num)
                                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                                (((int_pow :int->num->int)
                                  ((int_of_num :num->int) ((((*) :num->num->num) (a :num)) (b :num))))
                                 ((((DIV) :num->num->num)
                                   ((((-) :num->num->num) (p :num))
                                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                               ((int_mod :int->int->int->bool) ((int_of_num :num->int) (p :num)))) [sufficient17] by (REWRITE_TAC [GSYM INT_POW_MUL; GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE), hyp, case_hyp16;
                              (jacobi (a,p) == &a pow ((p - 1) DIV 2)) (mod &p) /\
                              (jacobi (b,p) == &b pow ((p - 1) DIV 2)) (mod &p) /\
                              (jacobi (a * b,p) == &(a * b) pow ((p - 1) DIV 2)) (mod &p)
                              ==> (jacobi (a * b,p) == jacobi (a,p) * jacobi (b,p)) (mod &p) [sufficient16] by MATCH_MP_TAC
                                (INTEGER_RULE
                                   (parse_term
                                      "(a' * b':int == c') (mod p)\n        ==> (a == a') (mod p) /\\ (b == b') (mod p) /\\ (c == c') (mod p)\n            ==> (c == a * b) (mod p)")), hyp, case_hyp16, sufficient17;
                              (prime p /\ ~(p = 2)
                               ==> (jacobi (a,p) == &a pow ((p - 1) DIV 2)) (mod &p))
                              ==> (prime p /\ ~(p = 2)
                                   ==> (jacobi (b,p) == &b pow ((p - 1) DIV 2)) (mod &p))
                              ==> (prime p /\ ~(p = 2)
                                   ==> (jacobi (a * b,p) == &(a * b) pow ((p - 1) DIV 2)) (mod &p))
                              ==> (jacobi (a * b,p) == jacobi (a,p) * jacobi (b,p)) (mod &p) [sufficient15] by ASM_REWRITE_TAC [IMP_IMP; GSYM CONJ_ASSOC], hyp, case_hyp16, sufficient16;
                              (prime p /\ ~(p = 2)
                               ==> (jacobi (b,p) == &b pow ((p - 1) DIV 2)) (mod &p))
                              ==> (prime p /\ ~(p = 2)
                                   ==> (jacobi (a * b,p) == &(a * b) pow ((p - 1) DIV 2)) (mod &p))
                              ==> (jacobi (a * b,p) == jacobi (a,p) * jacobi (b,p)) (mod &p) [sufficient14] by MP_TAC (SPECL [parse_term "a:num"; parse_term "p:num"] JACOBI_EULER), hyp, case_hyp16, sufficient15;
                              (prime p /\ ~(p = 2)
                               ==> (jacobi (a * b,p) == &(a * b) pow ((p - 1) DIV 2)) (mod &p))
                              ==> (jacobi (a * b,p) == jacobi (a,p) * jacobi (b,p)) (mod &p) [sufficient13] by MP_TAC (SPECL [parse_term "b:num"; parse_term "p:num"] JACOBI_EULER), hyp, case_hyp16, sufficient14;
                            qed by MP_TAC (SPECL [parse_term "a * b:num"; parse_term "p:num"] JACOBI_EULER), hyp, case_hyp16, sufficient13;
                          end;
                        qed by MATCH_MP_TAC INT_CONG_IMP_EQ, sufficient12;
                      end;
                    qed by AP_TERM_TAC, sufficient10;
                  qed by AP_THM_TAC, hyp, sufficient9;
                end;
              qed by DISCH_THEN ((o) ASSUME_TAC CONJUNCT1), sufficient8;
            qed by POP_ASSUM_LIST (K ALL_TAC), case_hyp8, sufficient7;
          qed by REWRITE_TAC [FORALL_IN_GSPEC; GSYM INT_POW_MUL], sufficient6;
        qed by MATCH_MP_TAC IPRODUCT_EQ, sufficient5;
      qed by ASM_SIMP_TAC [GSYM IPRODUCT_MUL; FINITE_SPECIAL_DIVISORS], case_hyp8, sufficient4;
    qed by ASM_REWRITE_TAC [], case_hyp8, sufficient3;
  qed by ONCE_REWRITE_TAC [JACOBI], case_hyp8, sufficient2;
end;
|miz}));;

let JACOBI_REXP = Miz3_inline.prove
 (`!a n k. jacobi(a,n EXP k) = jacobi(a,n) pow k`,
  ("@binding:Library/jacobi.ml:251:4:JACOBI_REXP:0", {miz|forall a n k. jacobi (a,n EXP k) = jacobi (a,n) pow k
proof
  let a be num;
  let n be num;
  jacobi (a,n EXP 0) = jacobi (a,n) pow 0 [base] by ASM_REWRITE_TAC [EXP; JACOBI_RMUL; JACOBI_1; INT_POW];
  now [step]
    let k be num;
    assume jacobi (a,n EXP k) = jacobi (a,n) pow k [hyp];
    thus jacobi (a,n EXP SUC k) = jacobi (a,n) pow SUC k by ASM_REWRITE_TAC [EXP; JACOBI_RMUL; JACOBI_1; INT_POW], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let JACOBI_LEXP = Miz3_inline.prove
 (`!a n k. jacobi(a EXP k,n) = jacobi(a,n) pow k`,
  ("@binding:Library/jacobi.ml:256:4:JACOBI_LEXP:0", {miz|forall a n k. jacobi (a EXP k,n) = jacobi (a,n) pow k
proof
  let a be num;
  let n be num;
  jacobi (a EXP 0,n) = jacobi (a,n) pow 0 [base] by ASM_REWRITE_TAC [EXP; JACOBI_LMUL; JACOBI_1; INT_POW];
  now [step]
    let k be num;
    assume jacobi (a EXP k,n) = jacobi (a,n) pow k [hyp];
    thus jacobi (a EXP SUC k,n) = jacobi (a,n) pow SUC k by ASM_REWRITE_TAC [EXP; JACOBI_LMUL; JACOBI_1; INT_POW], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let JACOBI_EXP_2 = Miz3_inline.prove
 (`!a k. jacobi(a,2 EXP k) = if k = 0 then &1 else &(a MOD 2)`,
  ("@binding:Library/jacobi.ml:262:4:JACOBI_EXP_2:0", {miz|forall a k. jacobi (a,2 EXP k) = (if k = 0 then &1 else &(a MOD 2))
proof
  let a k be num;
  &(a MOD 2) pow k = (if k = 0 then (&1 :int) else &(a MOD 2)) [sufficient]
  proof
    now [first]
      assume k = 0 [hyp];
      thus &(a MOD 2) pow k = (&1 :int) by ASM_REWRITE_TAC [INT_POW], hyp;
    end;
    now [second]
      assume ~(k = 0) [hyp2];
      thus ((((=) :int->int->bool)
        (((int_pow :int->num->int)
          ((int_of_num :num->int)
           ((((MOD) :num->num->num) (a :num))
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))) (k :num)))
       ((int_of_num :num->int)
        ((((MOD) :num->num->num) (a :num))
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
      proof
        0 EXP k = 0 [first2] by ASM_REWRITE_TAC [EXP_ZERO; EXP_ONE], hyp2;
        1 EXP k = 1 [second2] by ASM_REWRITE_TAC [EXP_ZERO; EXP_ONE];
        (if EVEN a then 0 else 1) EXP k = (if EVEN a then 0 else 1) [sufficient3] by COND_CASES_TAC, hyp2, first2, second2;
        (a MOD 2) EXP k = a MOD 2 [sufficient2] by REWRITE_TAC [MOD_2_CASES], sufficient3;
      qed by REWRITE_TAC [INT_OF_NUM_POW; INT_OF_NUM_EQ], sufficient2;
    end;
  qed by COND_CASES_TAC, first, second;
qed by REWRITE_TAC [JACOBI_REXP; JACOBI_2], sufficient;
|miz}));;

let JACOBI_EXP_2_ALT = Miz3_inline.prove
 (`!a k. jacobi(a,2 EXP k) = if k = 0 \/ ODD a then &1 else &0`,
  ("@binding:Library/jacobi.ml:270:4:JACOBI_EXP_2_ALT:0", {miz|forall a k. jacobi (a,2 EXP k) = (if k = 0 \/ ODD a then &1 else &0)
proof
  let a k be num;
  (if ODD a then (&1 :int) else &0) pow k =
  (if k = 0 \/ ODD a then (&1 :int) else &0) [sufficient]
  proof
    cases;
    suppose ODD a [case_hyp];
    qed by ASM_REWRITE_TAC [INT_POW_ONE; INT_POW_ZERO], case_hyp;
    suppose ~ODD a [case_hyp2];
    qed by ASM_REWRITE_TAC [INT_POW_ONE; INT_POW_ZERO], case_hyp2;
  end;
qed by REWRITE_TAC [JACOBI_REXP; JACOBI_2_CASES], sufficient;
|miz}));;

let JACOBI_NPRODUCT_RIGHT = Miz3_inline.prove
 (`!a (n:A->num) k.
        FINITE k
        ==> jacobi(a,nproduct k n) = iproduct k (\i. jacobi(a,n i))`,
  ("@binding:Library/jacobi.ml:275:4:JACOBI_NPRODUCT_RIGHT:0", {miz|!(a:num) (n:A->num) (k:A->bool). (FINITE k ==> jacobi (a,nproduct k n) = iproduct k (\i. jacobi (a,n i)))
proof
  let a be num;
  let n be A->num;
  jacobi (a,nproduct {} n) = iproduct {} (\i. jacobi (a,n i)) /\
  (forall x k.
       jacobi (a,nproduct k n) = iproduct k (\i. jacobi (a,n i)) /\
       ~(x IN k) /\
       FINITE k
       ==> jacobi (a,nproduct (x INSERT k) n) =
           iproduct (x INSERT k) (\i. jacobi (a,n i))) [sufficient] by ASM_SIMP_TAC [NPRODUCT_CLAUSES; JACOBI_RMUL; JACOBI_1; IPRODUCT_CLAUSES];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let JACOBI_NPRODUCT_LEFT = Miz3_inline.prove
 (`!(a:A->num) n k.
        FINITE k
        ==> jacobi(nproduct k a,n) = iproduct k (\i. jacobi(a i,n))`,
  ("@binding:Library/jacobi.ml:282:4:JACOBI_NPRODUCT_LEFT:0", {miz|!(a:A->num) (n:num) (k:A->bool). (FINITE k ==> jacobi (nproduct k a,n) = iproduct k (\i. jacobi (a i,n)))
proof
  let a be A->num;
  let n be num;
  jacobi (nproduct {} a,n) = iproduct {} (\i. jacobi (a i,n)) /\
  (forall x k.
       jacobi (nproduct k a,n) = iproduct k (\i. jacobi (a i,n)) /\
       ~(x IN k) /\
       FINITE k
       ==> jacobi (nproduct (x INSERT k) a,n) =
           iproduct (x INSERT k) (\i. jacobi (a i,n))) [sufficient] by ASM_SIMP_TAC [NPRODUCT_CLAUSES; JACOBI_LMUL; JACOBI_1; IPRODUCT_CLAUSES];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let JACOBI_CONG = Miz3_inline.prove
 (`!a b n. (a == b) (mod n) ==> jacobi(a,n) = jacobi(b,n)`,
  ("@binding:Library/jacobi.ml:289:4:JACOBI_CONG:0", {miz|forall a b n. (a == b) (mod n) ==> jacobi (a,n) = jacobi (b,n)
proof
  let a b n be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_SIMP_TAC [CONG_MOD_0], case_hyp;
  suppose ~(n = 0) [case_hyp2];
    assume (a == b) (mod n) [hyp];
    ((((=) :int->int->bool)
      (((iproduct :(num->bool)->(num->int)->int)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(p :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
               (((num_divides :num->num->bool) (p :num)) (n :num))))
             (p :num)))))))
       (\(p :num).
        (((int_pow :int->num->int)
          ((((COND :bool->int->int->int)
             (((num_divides :num->num->bool) (p :num)) (a :num)))
            ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))
           ((((COND :bool->int->int->int)
              (((?) :(num->bool)->bool)
               (\(x :num).
                (((((==) :num->num->(num->num->bool)->bool)
                   ((((EXP) :num->num->num) (x :num))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (a :num)) ((num_mod :num->num->num->bool) (p :num))))))
             ((int_of_num :num->int)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            ((int_neg :int->int)
             ((int_of_num :num->int)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
         (((index :num->num->num) (p :num)) (n :num))))))
     (((iproduct :(num->bool)->(num->int)->int)
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(p :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
              (((num_divides :num->num->bool) (p :num)) (n :num))))
            (p :num)))))))
      (\(p :num).
       (((int_pow :int->num->int)
         ((((COND :bool->int->int->int)
            (((num_divides :num->num->bool) (p :num)) (b :num)))
           ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))
          ((((COND :bool->int->int->int)
             (((?) :(num->bool)->bool)
              (\(x :num).
               (((((==) :num->num->(num->num->bool)->bool)
                  ((((EXP) :num->num->num) (x :num))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (b :num)) ((num_mod :num->num->num->bool) (p :num))))))
            ((int_of_num :num->int)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           ((int_neg :int->int)
            ((int_of_num :num->int)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
        (((index :num->num->num) (p :num)) (n :num)))))) [sufficient]
    proof
      forall x.
          x IN {p | prime p /\ p divides n}
          ==> (\p.
                   (if p divides a
                    then (&0 :int)
                    else if exists x. (x EXP 2 == a) (mod p)
                         then &1
                         else -- &1) pow
                   index p n)
              x =
              (\p.
                   (if p divides b
                    then (&0 :int)
                    else if exists x. (x EXP 2 == b) (mod p)
                         then &1
                         else -- &1) pow
                   index p n)
              x [sufficient2]
      proof
        forall p.
            prime p /\ p divides n
            ==> (if p divides a
                 then (&0 :int)
                 else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) pow
                index p n =
                (if p divides b
                 then (&0 :int)
                 else if exists x. (x EXP 2 == b) (mod p) then &1 else -- &1) pow
                index p n [sufficient3]
        proof
          let p be num;
          assume prime p /\ p divides n [hyp2];
          (p divides n /\ (a == b) (mod n) ==> (a == b) (mod p))
          ==> (if (0 == a) (mod p)
               then (&0 :int)
               else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) pow
              index p n =
              (if (0 == b) (mod p)
               then (&0 :int)
               else if exists x. (x EXP 2 == b) (mod p) then &1 else -- &1) pow
              index p n [sufficient5] by ASM_MESON_TAC [CONG_TRANS; CONG_SYM], case_hyp2, hyp, hyp2;
          (if (0 == a) (mod p)
           then (&0 :int)
           else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) pow
          index p n =
          (if (0 == b) (mod p)
           then (&0 :int)
           else if exists x. (x EXP 2 == b) (mod p) then &1 else -- &1) pow
          index p n [sufficient4] by MP_TAC
            (NUMBER_RULE
               (parse_term "p divides n /\\ (a:num == b) (mod n) ==> (a == b) (mod p)")), case_hyp2, hyp, hyp2, sufficient5;
        qed by REWRITE_TAC [NUMBER_RULE (parse_term "p divides a <=> (0 == a) (mod p)")], sufficient4;
      qed by REWRITE_TAC [FORALL_IN_GSPEC], sufficient3;
    qed by MATCH_MP_TAC IPRODUCT_EQ, sufficient2;
  qed by ASM_REWRITE_TAC [jacobi], case_hyp2, hyp, sufficient;
end;
|miz}));;

let JACOBI_MOD_GEN = Miz3_inline.prove
 (`!a m n. n divides m ==> jacobi(a MOD m,n) = jacobi(a,n)`,
  ("@binding:Library/jacobi.ml:299:4:JACOBI_MOD_GEN:0", {miz|forall a m n. n divides m ==> jacobi (a MOD m,n) = jacobi (a,n)
proof
  let a m n be num;
  assume n divides m [hyp];
  (a MOD m == a) (mod m) [sufficient2] by REWRITE_TAC [CONG_LMOD; CONG_REFL];
  (a MOD m == a) (mod n) [sufficient] by FIRST_X_ASSUM
    ((o) MATCH_MP_TAC
       (MATCH_MP
          (NUMBER_RULE
             (parse_term
                "(n:num) divides m ==> (x == y) (mod m) ==> (x == y) (mod n)")))), hyp, sufficient2;
qed by MATCH_MP_TAC JACOBI_CONG, sufficient;
|miz}));;

let JACOBI_MOD = Miz3_inline.prove
 (`!a n. jacobi(a MOD n,n) = jacobi(a,n)`,
  ("@binding:Library/jacobi.ml:306:4:JACOBI_MOD:0", {miz|forall a n. jacobi (a MOD n,n) = jacobi (a,n) by SIMP_TAC [JACOBI_MOD_GEN; DIVIDES_REFL];
|miz}));;

let JACOBI_SQUARED = Miz3_inline.prove
 (`(!a n. jacobi(a EXP 2,n) = if coprime(a,n) then &1 else &0) /\
   (!a n. jacobi(a,n EXP 2) = if coprime(a,n) then &1 else &0)`,
  ("@binding:Library/jacobi.ml:310:4:JACOBI_SQUARED:0", {miz|(forall a n. jacobi (a EXP 2,n) = (if coprime (a,n) then &1 else &0)) /\
(forall a n. jacobi (a,n EXP 2) = (if coprime (a,n) then &1 else &0))
proof
  now [first]
    let a n be num;
    thus jacobi (a EXP 2,n) = (if coprime (a,n) then &1 else &0)
    proof
      jacobi (a,n) * jacobi (a,n) = (if coprime (a,n) then &1 else &0) [sufficient]
      proof
        jacobi (a,n) * jacobi (a,n) = (if ~coprime (a,n) then &0 else &1) [sufficient2]
        proof
          jacobi (a,n) * jacobi (a,n) = (if jacobi (a,n) = &0 then &0 else &1) [sufficient3]
          proof
            jacobi (a,n) = -- &1 \/ jacobi (a,n) = &0 \/ jacobi (a,n) = &1
            ==> jacobi (a,n) * jacobi (a,n) =
                (if jacobi (a,n) = &0 then &0 else &1) [sufficient4]
            proof
              now [branch]
                assume jacobi (a,n) = -- &1 [hyp];
                thus jacobi (a,n) * jacobi (a,n) = (if jacobi (a,n) = &0 then &0 else &1) by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp;
              end;
              now [branch2]
                assume jacobi (a,n) = &0 [hyp2];
                thus jacobi (a,n) * jacobi (a,n) = (if jacobi (a,n) = &0 then &0 else &1) by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp2;
              end;
              now [branch3]
                assume jacobi (a,n) = &1 [hyp3];
                thus jacobi (a,n) * jacobi (a,n) = (if jacobi (a,n) = &0 then &0 else &1) by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp3;
              end;
            qed by STRIP_TAC, branch, branch2, branch3;
          qed by MP_TAC (SPECL [parse_term "a:num"; parse_term "n:num"] JACOBI_CASES), sufficient4;
        qed by REWRITE_TAC [GSYM JACOBI_EQ_0], sufficient3;
      qed by ONCE_REWRITE_TAC [GSYM COND_SWAP], sufficient2;
    qed by REWRITE_TAC [EXP_2; JACOBI_LMUL; JACOBI_RMUL], sufficient;
  end;
  now [second]
    let a n be num;
    thus jacobi (a,n EXP 2) = (if coprime (a,n) then &1 else &0)
    proof
      jacobi (a,n) * jacobi (a,n) = (if coprime (a,n) then &1 else &0) [sufficient5]
      proof
        jacobi (a,n) * jacobi (a,n) = (if ~coprime (a,n) then &0 else &1) [sufficient6]
        proof
          jacobi (a,n) * jacobi (a,n) = (if jacobi (a,n) = &0 then &0 else &1) [sufficient7]
          proof
            jacobi (a,n) = -- &1 \/ jacobi (a,n) = &0 \/ jacobi (a,n) = &1
            ==> jacobi (a,n) * jacobi (a,n) =
                (if jacobi (a,n) = &0 then &0 else &1) [sufficient8]
            proof
              now [branch4]
                assume jacobi (a,n) = -- &1 [hyp4];
                thus jacobi (a,n) * jacobi (a,n) = (if jacobi (a,n) = &0 then &0 else &1) by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp4;
              end;
              now [branch5]
                assume jacobi (a,n) = &0 [hyp5];
                thus jacobi (a,n) * jacobi (a,n) = (if jacobi (a,n) = &0 then &0 else &1) by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp5;
              end;
              now [branch6]
                assume jacobi (a,n) = &1 [hyp6];
                thus jacobi (a,n) * jacobi (a,n) = (if jacobi (a,n) = &0 then &0 else &1) by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp6;
              end;
            qed by STRIP_TAC, branch4, branch5, branch6;
          qed by MP_TAC (SPECL [parse_term "a:num"; parse_term "n:num"] JACOBI_CASES), sufficient8;
        qed by REWRITE_TAC [GSYM JACOBI_EQ_0], sufficient7;
      qed by ONCE_REWRITE_TAC [GSYM COND_SWAP], sufficient6;
    qed by REWRITE_TAC [EXP_2; JACOBI_LMUL; JACOBI_RMUL], sufficient5;
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}));;

let JACOBI_MINUS1 = Miz3_inline.prove
 (`!n. ODD n ==> jacobi(n - 1,n) = --(&1) pow ((n - 1) DIV 2)`,
  ("@binding:Library/jacobi.ml:318:4:JACOBI_MINUS1:0", {miz|forall n. ODD n ==> jacobi (n - 1,n) = -- &1 pow ((n - 1) DIV 2)
proof
  (ODD 0 ==> jacobi (0 - 1,0) = -- &1 pow ((0 - 1) DIV 2)) /\
  (ODD 1 ==> jacobi (1 - 1,1) = -- &1 pow ((1 - 1) DIV 2)) /\
  (forall p n.
       prime p /\
       ~(n = 0) /\
       (ODD n ==> jacobi (n - 1,n) = -- &1 pow ((n - 1) DIV 2))
       ==> ODD (p * n)
       ==> jacobi (p * n - 1,p * n) = -- &1 pow ((p * n - 1) DIV 2)) [sufficient]
  proof
    jacobi (0,1) = -- &1 pow 0 /\
    (forall p n.
         prime p /\
         ~(n = 0) /\
         (ODD n ==> jacobi (n - 1,n) = -- &1 pow ((n - 1) DIV 2))
         ==> ODD (p * n)
         ==> jacobi (p * n - 1,p * n) = -- &1 pow ((p * n - 1) DIV 2)) [sufficient2]
    proof
      (&1 :int) = -- (&1 :int) pow 0 /\
      (forall p n.
           prime p /\
           ~(n = 0) /\
           (ODD n ==> jacobi (n - 1,n) = -- (&1 :int) pow ((n - 1) DIV 2))
           ==> ODD (p * n)
           ==> jacobi (p * n - 1,p * n) =
               -- (&1 :int) pow ((p * n - 1) DIV 2)) [sufficient3]
      proof
        forall p n.
            prime p /\
            ~(n = 0) /\
            (ODD n ==> jacobi (n - 1,n) = -- &1 pow ((n - 1) DIV 2))
            ==> ODD (p * n)
            ==> jacobi (p * n - 1,p * n) = -- &1 pow ((p * n - 1) DIV 2) [sufficient4]
        proof
          let p n be num;
          cases;
          suppose ODD n [case_hyp];
            prime p /\ ~(n = 0) /\ jacobi (n - 1,n) = -- &1 pow ((n - 1) DIV 2)
            ==> ODD p
            ==> jacobi (p * n - 1,p * n) = -- &1 pow ((p * n - 1) DIV 2) [sufficient5]
            proof
              cases;
              suppose p = 2 [case_hyp2];
              qed by ASM_REWRITE_TAC [ARITH], case_hyp2;
              suppose ~(p = 2) [case_hyp3];
                assume prime p /\ ~(n = 0) /\ jacobi (n - 1,n) = -- &1 pow ((n - 1) DIV 2) [hyp];
                prime p [part] by MESON_TAC, hyp;
                ~(n = 0) [part2] by MESON_TAC, hyp;
                jacobi (n - 1,n) = -- &1 pow ((n - 1) DIV 2) [part3] by MESON_TAC, hyp;
                assume ODD p [hyp2];
                jacobi (p * n - 1,p) * jacobi (p * n - 1,n) =
                -- &1 pow ((p * n - 1) DIV 2) [sufficient6]
                proof
                  now [sufficient7]
                    assume ~(p = 0) [hyp3];
                    thus jacobi (p * n - 1,p) * jacobi (p * n - 1,n) =
                    -- &1 pow ((p * n - 1) DIV 2)
                    proof
                      jacobi (p * n - 1,n) = jacobi (n - 1,n) [first]
                      proof
                        1 <= p * n /\ 1 <= n [sufficient10] by ASM_REWRITE_TAC [ARITH_RULE (parse_term "1 <= n <=> ~(n = 0)"); MULT_EQ_0], case_hyp, case_hyp3, part, part2, part3, hyp2, hyp3;
                        (p * n == n) (mod n) /\ (1 == 1) (mod n) /\ 1 <= p * n /\ 1 <= n [sufficient9] by REPLICATE_TAC 2 (thenl_ CONJ_TAC [CONV_TAC NUMBER_RULE; ALL_TAC]), case_hyp, case_hyp3, part, part2, part3, hyp2, hyp3, sufficient10;
                        (p * n - 1 == n - 1) (mod n) [sufficient8] by MATCH_MP_TAC CONG_SUB, sufficient9;
                      qed by MATCH_MP_TAC JACOBI_CONG, sufficient8;
                      jacobi (p * n - 1,p) * jacobi (n - 1,n) = -- &1 pow ((p * n - 1) DIV 2) [second]
                      proof
                        jacobi (p * n - 1,p) * -- &1 pow ((n - 1) DIV 2) =
                        -- &1 pow ((p * n - 1) DIV 2) [sufficient11]
                        proof
                          jacobi (p * n - 1,p) = -- &1 pow ((p - 1) DIV 2) [first2]
                          proof
                            exists n'.
                                abs (jacobi (p * n - 1,p) - -- &1 pow ((p - 1) DIV 2)) < n' /\
                                (jacobi (p * n - 1,p) == -- &1 pow ((p - 1) DIV 2)) (mod n') [sufficient12]
                            proof
                              take (&p :int);
                              thus abs (jacobi (p * n - 1,p) - -- &1 pow ((p - 1) DIV 2)) < &p
                              proof
                                abs (jacobi (p * n - 1,p)) <= (&1 :int) /\
                                abs (-- (&1 :int) pow ((p - 1) DIV 2)) <= (&1 :int) /\
                                (&3 :int) <= &p [sufficient18]
                                proof
                                  abs (-- (&1 :int) pow ((p - 1) DIV 2)) <= (&1 :int) /\ 3 <= p [sufficient19]
                                  proof
                                    thus abs (-- (&1 :int) pow ((p - 1) DIV 2)) <= (&1 :int) by (REWRITE_TAC [INT_ABS_POW; INT_ABS_NEG; INT_POW_ONE; INT_ABS_NUM] THEN REWRITE_TAC [INT_LE_REFL]), case_hyp, case_hyp3, part, part2, part3, hyp2, hyp3;
                                    thus 3 <= p by ASM_MESON_TAC [ODD_PRIME; PRIME_ODD], case_hyp, case_hyp3, part, part2, part3, hyp2, hyp3;
                                  end;
                                qed by REWRITE_TAC [INT_OF_NUM_LE; JACOBI_BOUND], sufficient19;
                              qed by MATCH_MP_TAC
                                (INT_ARITH
                                   (parse_term
                                      "abs(x:int) <= &1 /\\ abs(y) <= &1 /\\ &3 <= p ==> abs(x - y) < p")), case_hyp, case_hyp3, part, part2, part3, hyp2, hyp3, sufficient18;
                              thus (jacobi (p * n - 1,p) == -- &1 pow ((p - 1) DIV 2)) (mod &p)
                              proof
                                (&(p * n) - (&1 :int) == -- (&1 :int)) (mod &p) [sufficient17] by (REWRITE_TAC [GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE), case_hyp, case_hyp3, part, part2, part3, hyp2, hyp3;
                                (&(p * n - 1) == -- (&1 :int)) (mod &p) [sufficient16] by ASM_SIMP_TAC [GSYM INT_OF_NUM_SUB; LE_1; MULT_EQ_0], case_hyp, case_hyp3, part, part2, part3, hyp2, hyp3, sufficient17;
                                (&(p * n - 1) pow ((p - 1) DIV 2) == -- (&1 :int) pow ((p - 1) DIV 2))
                                (mod &p) [sufficient15] by MATCH_MP_TAC INT_CONG_POW, sufficient16;
                                (jacobi (p * n - 1,p) == &(p * n - 1) pow ((p - 1) DIV 2)) (mod &p)
                                ==> (jacobi (p * n - 1,p) == -- &1 pow ((p - 1) DIV 2)) (mod &p) [sufficient14] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] INT_CONG_TRANS), sufficient15;
                                (prime p
                                 ==> (jacobi (p * n - 1,p) ==
                                      &(p * n - 1) pow (if p = 2 then 1 else (p - 1) DIV 2))
                                     (mod &p))
                                ==> (jacobi (p * n - 1,p) == -- &1 pow ((p - 1) DIV 2)) (mod &p) [sufficient13] by ASM_REWRITE_TAC [], case_hyp, case_hyp3, part, part2, part3, hyp2, hyp3, sufficient14;
                              qed by MP_TAC (SPECL [parse_term "p * n - 1"; parse_term "p:num"] JACOBI_EULER_ALT), case_hyp, case_hyp3, part, part2, part3, hyp2, hyp3, sufficient13;
                            end;
                          qed by MATCH_MP_TAC INT_CONG_IMP_EQ, sufficient12;
                          -- (&1 :int) pow ((p - 1) DIV 2) * -- (&1 :int) pow ((n - 1) DIV 2) =
                          -- (&1 :int) pow ((p * n - 1) DIV 2) [second2]
                          proof
                            -- (&1 :int) pow ((p - 1) DIV 2 + (n - 1) DIV 2) =
                            -- (&1 :int) pow ((p * n - 1) DIV 2) [sufficient20]
                            proof
                              (if EVEN ((p - 1) DIV 2 + (n - 1) DIV 2)
                               then (&1 :int)
                               else -- (&1 :int)) =
                              (if EVEN ((p * n - 1) DIV 2) then (&1 :int) else -- (&1 :int)) [sufficient21]
                              proof
                                COND (EVEN ((p - 1) DIV 2 + (n - 1) DIV 2)) (&1 :int) =
                                COND (EVEN ((p * n - 1) DIV 2)) (&1 :int) [sufficient22]
                                proof
                                  (COND :bool->int->int->int) (EVEN ((p - 1) DIV 2 + (n - 1) DIV 2)) =
                                  (COND :bool->int->int->int) (EVEN ((p * n - 1) DIV 2)) [sufficient23]
                                  proof
                                    EVEN ((p - 1) DIV 2 + (n - 1) DIV 2) <=> EVEN ((p * n - 1) DIV 2) [sufficient24]
                                    proof
                                      now [sufficient25]
                                        let m m' be num;
                                        assume ~(SUC (2 * m) = 2) [hyp4];
                                        assume prime (SUC (2 * m)) [hyp5];
                                        assume ~(SUC (2 * m') = 0) [hyp6];
                                        assume jacobi (SUC (2 * m') - 1,SUC (2 * m')) =
                                        -- &1 pow ((SUC (2 * m') - 1) DIV 2) [hyp7];
                                        assume ~(SUC (2 * m) = 0) [hyp8];
                                        thus EVEN ((SUC (2 * m) - 1) DIV 2 + (SUC (2 * m') - 1) DIV 2) <=>
                                        EVEN ((SUC (2 * m) * SUC (2 * m') - 1) DIV 2)
                                        proof
                                          EVEN ((2 * m) DIV 2 + (2 * m') DIV 2) <=>
                                          EVEN ((2 * ((m + m * 2 * m') + m')) DIV 2) [sufficient27] by (REWRITE_TAC [ARITH_RULE (parse_term "(2 * n) DIV 2 = n")] THEN REWRITE_TAC [EVEN_ADD; EVEN_MULT; ARITH]), hyp4, hyp5, hyp6, hyp7, hyp8;
                                          EVEN ((2 * m) DIV 2 + (2 * m') DIV 2) <=>
                                          EVEN (((2 * m + (2 * m) * 2 * m') + 2 * m') DIV 2) [sufficient26] by REWRITE_TAC [GSYM LEFT_ADD_DISTRIB; GSYM MULT_ASSOC], sufficient27;
                                        qed by REWRITE_TAC [SUC_SUB1; ADD_CLAUSES; MULT_CLAUSES], sufficient26;
                                      end;
                                    qed by REPEAT
                                      (FIRST_X_ASSUM
                                         ((o) (CHOOSE_THEN SUBST_ALL_TAC) (REWRITE_RULE [ODD_EXISTS]))), case_hyp, case_hyp3, part, part2, part3, hyp2, hyp3, sufficient25;
                                  qed by AP_TERM_TAC, sufficient24;
                                qed by AP_THM_TAC, case_hyp, case_hyp3, part, part2, part3, hyp2, hyp3, sufficient23;
                              qed by AP_THM_TAC, case_hyp, case_hyp3, part, part2, part3, hyp2, hyp3, sufficient22;
                            qed by REWRITE_TAC [INT_POW_NEG; INT_POW_ONE], sufficient21;
                          qed by REWRITE_TAC [GSYM INT_POW_ADD], sufficient20;
                        qed by SUBGOAL_THEN (parse_term "jacobi (p * n - 1,p) = --(&1) pow ((p - 1) DIV 2)")
                          SUBST1_TAC, case_hyp, case_hyp3, part, part2, part3, hyp2, hyp3, first2, second2;
                      qed by ASM_REWRITE_TAC [], case_hyp, case_hyp3, part, part2, part3, hyp2, hyp3, sufficient11;
                    qed by SUBGOAL_THEN (parse_term "jacobi(p * n - 1,n) = jacobi (n - 1,n)") SUBST1_TAC, case_hyp, case_hyp3, part, part2, part3, hyp2, hyp3, first, second;
                  end;
                qed by FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP PRIME_IMP_NZ)), case_hyp, case_hyp3, part, part2, part3, hyp2, sufficient7;
              qed by ASM_REWRITE_TAC [JACOBI_RMUL], case_hyp, case_hyp3, part, part2, part3, hyp2, sufficient6;
            end;
          qed by ASM_REWRITE_TAC [ODD_MULT], case_hyp, sufficient5;
          suppose ~ODD n [case_hyp4];
          qed by ASM_REWRITE_TAC [ODD_MULT], case_hyp4;
        end;
      qed by CONV_TAC INT_REDUCE_CONV, sufficient4;
    qed by REWRITE_TAC [JACOBI_0], sufficient3;
  qed by CONV_TAC NUM_REDUCE_CONV, sufficient2;
qed by MATCH_MP_TAC PRIME_FACTOR_INDUCT, sufficient;
|miz}));;

let JACOBI_MINUS1_CASES = Miz3_inline.prove
 (`!n. ODD n
       ==> jacobi(n - 1,n) =
           if (n == 1) (mod 4) then &1 else -- &1`,
  ("@binding:Library/jacobi.ml:358:4:JACOBI_MINUS1_CASES:0", {miz|!(n:num). (ODD n ==> jacobi (n - 1,n) = (if (n == 1) (mod 4) then &1 else -- &1))
proof
  forall n m.
      n = 2 * m + 1
      ==> -- (&1 :int) pow m =
          (if 2 divides m then (&1 :int) else -- (&1 :int)) [sufficient4] by REWRITE_TAC [INT_POW_NEG; INT_POW_ONE; DIVIDES_2];
  forall n m.
      n = 2 * m + 1
      ==> -- (&1 :int) pow m =
          (if (2 * m + 1 == 1) (mod 4) then (&1 :int) else -- (&1 :int)) [sufficient3] by SIMP_TAC
    [ARITH_EQ;
    ARITH_RULE (parse_term "4 = 2 * 2");
    NUMBER_RULE
      (parse_term
         "~(t = 0) ==> ((t * n + 1 == 1) (mod (t * t)) <=> t divides n)")], sufficient4;
  forall n m.
      n = 2 * m + 1
      ==> -- (&1 :int) pow (((2 * m + 1) - 1) DIV 2) =
          (if (2 * m + 1 == 1) (mod 4) then (&1 :int) else -- (&1 :int)) [sufficient2] by REWRITE_TAC [ARITH_RULE (parse_term "((2 * n + 1) - 1) DIV 2 = n")], sufficient3;
  forall n.
      ODD n
      ==> -- (&1 :int) pow ((n - 1) DIV 2) =
          (if (n == 1) (mod 4) then (&1 :int) else -- (&1 :int)) [sufficient] by SIMP_TAC [ODD_EXISTS; ADD1; LEFT_IMP_EXISTS_THM], sufficient2;
qed by SIMP_TAC [JACOBI_MINUS1], sufficient;
|miz}));;

let JACOBI_GAUSS_LEMMA = Miz3_inline.prove
 (`!a p. prime p /\ ~(p = 2)
         ==> jacobi(a,p) =
             if coprime(a,p)
             then --(&1) pow CARD {x | x IN 1 .. (p - 1) DIV 2 /\
                                       (p - 1) DIV 2 < (a * x) MOD p}
             else &0`,
  ("@binding:Library/jacobi.ml:369:4:JACOBI_GAUSS_LEMMA:0", {miz|!(a:num) (p:num). (prime p /\ ~(p = 2)
==> jacobi (a,p) =
    (if coprime (a,p)
     then -- &1 pow
          CARD
          {x | x IN 1..(p - 1) DIV 2 /\ (p - 1) DIV 2 < (a * x) MOD p}
     else &0))
proof
  let a p be num;
  assume prime p /\ ~(p = 2) [hyp];
  prime p [part] by MESON_TAC, hyp;
  ~(p = 2) [part2] by MESON_TAC, hyp;
  now [first]
    assume coprime (a,p) [hyp2];
    thus jacobi (a,p) =
    -- &1 pow
    CARD {x | x IN 1..(p - 1) DIV 2 /\ (p - 1) DIV 2 < (a * x) MOD p}
    proof
      ODD p [first2] by ASM_MESON_TAC [PRIME_ODD; ODD_PRIME], part, part2, hyp2;
      ODD p
      ==> jacobi (a,p) =
          -- &1 pow
          CARD {x | x IN 1..(p - 1) DIV 2 /\ (p - 1) DIV 2 < (a * x) MOD p} [second]
      proof
        forall m.
            p = SUC (2 * m)
            ==> jacobi (a,p) =
                -- &1 pow
                CARD
                {x | x IN 1..(p - 1) DIV 2 /\ (p - 1) DIV 2 < (a * x) MOD p} [sufficient]
        proof
          now [sufficient2]
            let r be num;
            thus p = SUC (2 * r)
            ==> jacobi (a,p) =
                -- &1 pow
                CARD {x | x IN 1..(p - 1) DIV 2 /\ (p - 1) DIV 2 < (a * x) MOD p}
            proof
              p = 2 * r + 1
              ==> jacobi (a,p) =
                  -- &1 pow
                  CARD {x | x IN 1..(p - 1) DIV 2 /\ (p - 1) DIV 2 < (a * x) MOD p} [sufficient3]
              proof
                now [sufficient4]
                  assume 2 * r + 1 = p [hyp3];
                  thus jacobi (a,p) =
                  -- &1 pow
                  CARD {x | x IN 1..(p - 1) DIV 2 /\ (p - 1) DIV 2 < (a * x) MOD p}
                  proof
                    (((?) :(int->bool)->bool)
                     (\(n :int).
                      ((((/\) :bool->bool->bool)
                        (((int_lt :int->int->bool)
                          ((int_abs :int->int)
                           (((int_sub :int->int->int)
                             ((jacobi :num#num->int)
                              ((((,) :num->num->num#num) (a :num)) (p :num))))
                            (((int_pow :int->num->int)
                              ((int_neg :int->int)
                               ((int_of_num :num->int)
                                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                             ((CARD :(num->bool)->num)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(x :num).
                                  ((((SETSPEC :num->bool->num->bool) (v :num))
                                    ((((/\) :bool->bool->bool)
                                      ((((IN) :num->(num->bool)->bool) (x :num))
                                       ((((..) :num->num->num->bool)
                                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                                        ((((DIV) :num->num->num)
                                          ((((-) :num->num->num) (p :num))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num) (_0 :num)))))
                                         ((NUMERAL :num->num)
                                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                                     ((((<) :num->num->bool)
                                       ((((DIV) :num->num->num)
                                         ((((-) :num->num->num) (p :num))
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num)))))
                                        ((NUMERAL :num->num)
                                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                                      ((((MOD) :num->num->num)
                                        ((((*) :num->num->num) (a :num)) (x :num)))
                                       (p :num))))) (x :num))))))))))) (n :int)))
                       (((((==) :int->int->(int->int->bool)->bool)
                          ((jacobi :num#num->int)
                           ((((,) :num->num->num#num) (a :num)) (p :num))))
                         (((int_pow :int->num->int)
                           ((int_neg :int->int)
                            ((int_of_num :num->int)
                             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(x :num).
                               ((((SETSPEC :num->bool->num->bool) (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool) (x :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                                     ((((DIV) :num->num->num)
                                       ((((-) :num->num->num) (p :num))
                                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                                      ((NUMERAL :num->num)
                                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                                  ((((<) :num->num->bool)
                                    ((((DIV) :num->num->num)
                                      ((((-) :num->num->num) (p :num))
                                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                                     ((NUMERAL :num->num)
                                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                                   ((((MOD) :num->num->num)
                                     ((((*) :num->num->num) (a :num)) (x :num))) (p :num)))))
                                (x :num))))))))) ((int_mod :int->int->int->bool) (n :int)))))) [sufficient5]
                    proof
                      take (&p :int);
                      thus abs
                      (jacobi (a,p) -
                       -- &1 pow
                       CARD {x | x IN 1..(p - 1) DIV 2 /\ (p - 1) DIV 2 < (a * x) MOD p}) <
                      &p
                      proof
                        abs (jacobi (a,p)) <= (&1 :int) /\
                        abs
                        (-- (&1 :int) pow
                         CARD {x | x IN 1..(p - 1) DIV 2 /\ (p - 1) DIV 2 < (a * x) MOD p}) <=
                        (&1 :int) /\
                        (&3 :int) <= &p [sufficient52]
                        proof
                          abs
                          (-- (&1 :int) pow
                           CARD {x | x IN 1..(p - 1) DIV 2 /\ (p - 1) DIV 2 < (a * x) MOD p}) <=
                          (&1 :int) /\
                          3 <= p [sufficient53]
                          proof
                            thus abs
                            (-- (&1 :int) pow
                             CARD {x | x IN 1..(p - 1) DIV 2 /\ (p - 1) DIV 2 < (a * x) MOD p}) <=
                            (&1 :int) by SIMP_TAC [INT_ABS_POW; INT_ABS_NEG; INT_POW_ONE; INT_ABS_NUM; INT_LE_REFL];
                            thus 3 <= p by ASM_MESON_TAC [ODD_PRIME; PRIME_ODD], part, part2, hyp2, hyp3;
                          end;
                        qed by REWRITE_TAC [INT_OF_NUM_LE; JACOBI_BOUND], sufficient53;
                      qed by MATCH_MP_TAC
                        (INT_ARITH
                           (parse_term
                              "abs(x:int) <= &1 /\\ abs(y) <= &1 /\\ &3 <= p ==> abs(x - y) < p")), part, part2, hyp2, hyp3, sufficient52;
                      thus (jacobi (a,p) ==
                       -- &1 pow
                       CARD {x | x IN 1..(p - 1) DIV 2 /\ (p - 1) DIV 2 < (a * x) MOD p})
                      (mod &p)
                      proof
                        (prime p /\ ~(p = 2)
                         ==> (jacobi (a,p) == &a pow ((p - 1) DIV 2)) (mod &p))
                        ==> (jacobi (a,p) ==
                             -- &1 pow
                             CARD {x | x IN 1..(p - 1) DIV 2 /\ (p - 1) DIV 2 < (a * x) MOD p})
                            (mod &p) [sufficient6]
                        proof
                          (jacobi (a,p) == &a pow ((p - 1) DIV 2)) (mod &p)
                          ==> (jacobi (a,p) ==
                               -- &1 pow
                               CARD {x | x IN 1..(p - 1) DIV 2 /\ (p - 1) DIV 2 < (a * x) MOD p})
                              (mod &p) [sufficient7]
                          proof
                            (&a pow ((p - 1) DIV 2) ==
                             -- (&1 :int) pow
                             CARD {x | x IN 1..(p - 1) DIV 2 /\ (p - 1) DIV 2 < (a * x) MOD p})
                            (mod &p) [sufficient8]
                            proof
                              (p - 1) DIV 2 = r [first3] by (EXPAND_TAC "p" THEN ARITH_TAC), part, part2, hyp2, hyp3;
                              (&a pow r ==
                               -- (&1 :int) pow CARD {x | x IN 1..r /\ r < (a * x) MOD p})
                              (mod &p) [second2]
                              proof
                                (((?) :(int->bool)->bool)
                                 (\(c :int).
                                  ((((/\) :bool->bool->bool)
                                    ((((=) :int->int->bool)
                                      (((int_pow :int->num->int)
                                        (((int_pow :int->num->int)
                                          ((int_neg :int->int)
                                           ((int_of_num :num->int)
                                            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                                         ((CARD :(num->bool)->num)
                                          ((GSPEC :(num->bool)->num->bool)
                                           (\(v :num).
                                            (((?) :(num->bool)->bool)
                                             (\(x :num).
                                              ((((SETSPEC :num->bool->num->bool) (v :num))
                                                ((((/\) :bool->bool->bool)
                                                  ((((IN) :num->(num->bool)->bool) (x :num))
                                                   ((((..) :num->num->num->bool)
                                                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                                                    (r :num))))
                                                 ((((<) :num->num->bool) (r :num))
                                                  ((((MOD) :num->num->num)
                                                    ((((*) :num->num->num) (a :num)) (x :num)))
                                                   (p :num))))) (x :num)))))))))
                                       ((NUMERAL :num->num)
                                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                                     ((int_of_num :num->int)
                                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                                   ((((/\) :bool->bool->bool)
                                     ((int_coprime :int#int->bool)
                                      ((((,) :int->int->int#int) ((int_of_num :num->int) (p :num)))
                                       (c :int))))
                                    (((((==) :int->int->(int->int->bool)->bool)
                                       (((int_mul :int->int->int)
                                         (((int_pow :int->num->int) ((int_of_num :num->int) (a :num)))
                                          (r :num)))
                                        (((int_mul :int->int->int)
                                          (((int_pow :int->num->int)
                                            ((int_neg :int->int)
                                             ((int_of_num :num->int)
                                              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                                           ((CARD :(num->bool)->num)
                                            ((GSPEC :(num->bool)->num->bool)
                                             (\(v :num).
                                              (((?) :(num->bool)->bool)
                                               (\(x :num).
                                                ((((SETSPEC :num->bool->num->bool) (v :num))
                                                  ((((/\) :bool->bool->bool)
                                                    ((((IN) :num->(num->bool)->bool) (x :num))
                                                     ((((..) :num->num->num->bool)
                                                       ((NUMERAL :num->num)
                                                        ((BIT1 :num->num) (_0 :num)))) (r :num))))
                                                   ((((<) :num->num->bool) (r :num))
                                                    ((((MOD) :num->num->num)
                                                      ((((*) :num->num->num) (a :num)) (x :num)))
                                                     (p :num))))) (x :num))))))))) (c :int))))
                                      (c :int))
                                     ((int_mod :int->int->int->bool) ((int_of_num :num->int) (p :num)))))))) [sufficient9]
                                proof
                                  take iproduct (1..r) (\i. &i);
                                  -- (&1 :int) pow CARD {x | x IN 1..r /\ r < (a * x) MOD p} pow 2 =
                                  (&1 :int) [branch]
                                  proof
                                    -- (&1 :int) pow 2 pow CARD {x | x IN 1..r /\ r < (a * x) MOD p} =
                                    (&1 :int) [sufficient11] by (CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC [INT_POW_ONE]), part, part2, hyp2, hyp3;
                                    -- (&1 :int) pow (2 * CARD {x | x IN 1..r /\ r < (a * x) MOD p}) =
                                    (&1 :int) [sufficient10] by REWRITE_TAC [GSYM INT_POW_POW], sufficient11;
                                  qed by REWRITE_TAC [ONCE_REWRITE_RULE [MULT_SYM] INT_POW_POW], sufficient10;
                                  coprime (&p,iproduct (1..r) (\i. &i)) [branch2]
                                  proof
                                    forall i. i IN 1..r ==> coprime (&p,(\i. &i) i) [sufficient12]
                                    proof
                                      forall i. 1 <= i /\ i <= r ==> coprime (p,i) [sufficient13]
                                      proof
                                        let i be num;
                                        assume 1 <= i /\ i <= r [hyp4];
                                        1 <= i [part3] by MESON_TAC, hyp4;
                                        i <= r [part4] by MESON_TAC, hyp4;
                                        prime p /\ 0 < i /\ i < p [sufficient15] by (ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC), part, part2, hyp2, hyp3, part3, part4;
                                        coprime (i,p) [sufficient14] by MATCH_MP_TAC PRIME_COPRIME_LT, sufficient15;
                                      qed by ONCE_REWRITE_TAC [COPRIME_SYM], part, part2, hyp2, hyp3, part3, part4, sufficient14;
                                    qed by REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG; GSYM num_coprime], sufficient13;
                                  qed by MATCH_MP_TAC COPRIME_IPRODUCT, sufficient12;
                                  (&a pow r *
                                   -- &1 pow CARD {x | x IN 1..r /\ r < (a * x) MOD p} *
                                   iproduct (1..r) (\i. &i) ==
                                   iproduct (1..r) (\i. &i))
                                  (mod &p) [branch3]
                                  proof
                                    (&a pow CARD (1..r) *
                                     -- &1 pow CARD {x | x IN 1..r /\ r < (a * x) MOD p} *
                                     iproduct (1..r) (\i. &i) ==
                                     iproduct (1..r) (\i. &i))
                                    (mod &p) [sufficient16]
                                    proof
                                      (iproduct (1..r) (\x. &a) *
                                       iproduct {x | x IN 1..r /\ r < (a * x) MOD p} (\x. -- &1) *
                                       iproduct (1..r) (\i. &i) ==
                                       iproduct (1..r) (\i. &i))
                                      (mod &p) [sufficient17]
                                      proof
                                        (iproduct (1..r) (\x. &a) *
                                         iproduct (1..r) (\x. if r < (a * x) MOD p then -- &1 else &1) *
                                         iproduct (1..r) (\i. &i) ==
                                         iproduct (1..r) (\i. &i))
                                        (mod &p) [sufficient18]
                                        proof
                                          (FINITE (1..r) /\
                                           (forall x.
                                                x IN 1..r
                                                ==> ((\x. if x <= r then x else p - x) o (\x. (a * x) MOD p)) x IN
                                                    1..r) /\
                                           (forall x y.
                                                x IN 1..r /\
                                                y IN 1..r /\
                                                ((\x. if x <= r then x else p - x) o (\x. (a * x) MOD p)) x =
                                                ((\x. if x <= r then x else p - x) o (\x. (a * x) MOD p)) y
                                                ==> x = y)
                                           ==> iproduct (1..r)
                                               ((\i. &i) o
                                                (\x. if x <= r then x else p - x) o
                                                (\x. (a * x) MOD p)) =
                                               iproduct (1..r) (\i. &i))
                                          ==> (iproduct (1..r) (\x. &a) *
                                               iproduct (1..r) (\x. if r < (a * x) MOD p then -- &1 else &1) *
                                               iproduct (1..r) (\i. &i) ==
                                               iproduct (1..r) (\i. &i))
                                              (mod &p) [sufficient19]
                                          proof
                                            ((forall x.
                                                  x IN 1..r
                                                  ==> (if (a * x) MOD p <= r
                                                       then (a * x) MOD p
                                                       else p - (a * x) MOD p) IN
                                                      1..r) /\
                                             (forall x y.
                                                  x IN 1..r /\
                                                  y IN 1..r /\
                                                  (if (a * x) MOD p <= r then (a * x) MOD p else p - (a * x) MOD p) =
                                                  (if (a * y) MOD p <= r then (a * y) MOD p else p - (a * y) MOD p)
                                                  ==> x = y)
                                             ==> iproduct (1..r)
                                                 ((\i. &i) o
                                                  (\x. if x <= r then x else p - x) o
                                                  (\x. (a * x) MOD p)) =
                                                 iproduct (1..r) (\i. &i))
                                            ==> (iproduct (1..r) (\x. &a) *
                                                 iproduct (1..r) (\x. if r < (a * x) MOD p then -- &1 else &1) *
                                                 iproduct (1..r) (\i. &i) ==
                                                 iproduct (1..r) (\i. &i))
                                                (mod &p) [sufficient20]
                                            proof
                                              (forall x.
                                                   x IN 1..r
                                                   ==> (if (a * x) MOD p <= r
                                                        then (a * x) MOD p
                                                        else p - (a * x) MOD p) IN
                                                       1..r) /\
                                              (forall x y.
                                                   x IN 1..r /\
                                                   y IN 1..r /\
                                                   (if (a * x) MOD p <= r then (a * x) MOD p else p - (a * x) MOD p) =
                                                   (if (a * y) MOD p <= r then (a * y) MOD p else p - (a * y) MOD p)
                                                   ==> x = y) [first4]
                                              proof
                                                thus forall x.
                                                    x IN 1..r
                                                    ==> (if (a * x) MOD p <= r
                                                         then (a * x) MOD p
                                                         else p - (a * x) MOD p) IN
                                                        1..r
                                                proof
                                                  let x be num;
                                                  1 <= x /\ x <= r
                                                  ==> 1 <=
                                                      (if (a * x) MOD p <= r then (a * x) MOD p else p - (a * x) MOD p) /\
                                                      (if (a * x) MOD p <= r then (a * x) MOD p else p - (a * x) MOD p) <=
                                                      r [sufficient37]
                                                  proof
                                                    now [first7]
                                                      assume 1 <= x [hyp8];
                                                      assume x <= r [hyp9];
                                                      thus 1 <= (if (a * x) MOD p <= r then (a * x) MOD p else p - (a * x) MOD p)
                                                      proof
                                                        ~((if (a * x) MOD p <= r then (a * x) MOD p else p - (a * x) MOD p) =
                                                          0) [sufficient38]
                                                        proof
                                                          now [first8]
                                                            assume (a * x) MOD p <= r [hyp10];
                                                            thus ~((a * x) MOD p = 0)
                                                            proof
                                                              ~(p divides a * x) [sufficient39]
                                                              proof
                                                                ~(p divides a \/ p divides x) [sufficient40]
                                                                proof
                                                                  now [first9]
                                                                    assume p divides a [hyp11];
                                                                    thus false by ASM_MESON_TAC [coprime; DIVIDES_REFL; PRIME_1], part, part2, hyp2, hyp3, hyp8, hyp9, hyp10, hyp11;
                                                                  end;
                                                                  now [second5]
                                                                    assume p divides x [hyp12];
                                                                    thus false by ASM_MESON_TAC
                                                                      [DIVIDES_LE;
                                                                      ARITH_RULE (parse_term "~(1 <= 0)");
                                                                      ARITH_RULE (parse_term "~(2 * r + 1 <= i /\\ i <= r)")], part, part2, hyp2, hyp3, hyp8, hyp9, hyp10, hyp12;
                                                                  end;
                                                                qed by STRIP_TAC, part, part2, hyp2, hyp3, hyp8, hyp9, hyp10, first9, second5;
                                                              qed by ASM_SIMP_TAC [PRIME_DIVPROD_EQ], part, part2, hyp2, hyp3, hyp8, hyp9, hyp10, sufficient40;
                                                            qed by ASM_SIMP_TAC [GSYM DIVIDES_MOD; PRIME_IMP_NZ], part, part2, hyp2, hyp3, hyp8, hyp9, hyp10, sufficient39;
                                                          end;
                                                          now [second6]
                                                            assume ~((a * x) MOD p <= r) [hyp13];
                                                            thus ~(p - (a * x) MOD p = 0) by ASM_MESON_TAC [DIVISION; NOT_LE; SUB_EQ_0; PRIME_0], part, part2, hyp2, hyp3, hyp8, hyp9, hyp13;
                                                          end;
                                                        qed by COND_CASES_TAC, part, part2, hyp2, hyp3, hyp8, hyp9, first8, second6;
                                                      qed by REWRITE_TAC [ARITH_RULE (parse_term "1 <= x <=> ~(x = 0)")], sufficient38;
                                                    end;
                                                    now [second7]
                                                      assume 1 <= x [hyp14];
                                                      assume x <= r [hyp15];
                                                      thus (if (a * x) MOD p <= r then (a * x) MOD p else p - (a * x) MOD p) <= r by (EXPAND_TAC "p" THEN ARITH_TAC), part, part2, hyp2, hyp3, hyp14, hyp15;
                                                    end;
                                                  qed by REPEAT STRIP_TAC, part, part2, hyp2, hyp3, first7, second7;
                                                qed by REWRITE_TAC [IN_NUMSEG], sufficient37;
                                                thus forall x y.
                                                    x IN 1..r /\
                                                    y IN 1..r /\
                                                    (if (a * x) MOD p <= r then (a * x) MOD p else p - (a * x) MOD p) =
                                                    (if (a * y) MOD p <= r then (a * y) MOD p else p - (a * y) MOD p)
                                                    ==> x = y
                                                proof
                                                  now [sufficient21]
                                                    let i j be num;
                                                    thus i IN 1..r /\
                                                    j IN 1..r /\
                                                    (if (a * i) MOD p <= r then (a * i) MOD p else p - (a * i) MOD p) =
                                                    (if (a * j) MOD p <= r then (a * j) MOD p else p - (a * j) MOD p)
                                                    ==> i = j
                                                    proof
                                                      (1 <= i /\ i <= r) /\
                                                      (1 <= j /\ j <= r) /\
                                                      (if (a * i) MOD p <= r then (a * i) MOD p else p - (a * i) MOD p) =
                                                      (if (a * j) MOD p <= r then (a * j) MOD p else p - (a * j) MOD p)
                                                      ==> i = j [sufficient22]
                                                      proof
                                                        assume (1 <= i /\ i <= r) /\
                                                        (1 <= j /\ j <= r) /\
                                                        (if (a * i) MOD p <= r then (a * i) MOD p else p - (a * i) MOD p) =
                                                        (if (a * j) MOD p <= r then (a * j) MOD p else p - (a * j) MOD p) [hyp5];
                                                        1 <= i [part5] by MESON_TAC, hyp5;
                                                        i <= r [part6] by MESON_TAC, hyp5;
                                                        1 <= j [part7] by MESON_TAC, hyp5;
                                                        j <= r [part8] by MESON_TAC, hyp5;
                                                        (if (a * i) MOD p <= r then (a * i) MOD p else p - (a * i) MOD p) =
                                                        (if (a * j) MOD p <= r then (a * j) MOD p else p - (a * j) MOD p) [part9] by MESON_TAC, hyp5;
                                                        exists n. i < n /\ j < n /\ (i == j) (mod n) [sufficient23]
                                                        proof
                                                          take p;
                                                          (i == j) (mod p) [sufficient24]
                                                          proof
                                                            exists a. coprime (a,p) /\ (a * i == a * j) (mod p) [sufficient25]
                                                            proof
                                                              coprime (a,p) /\ (a * i == a * j) (mod p) [sufficient26]
                                                              proof
                                                                ((a * i) MOD p < p /\ (a * j) MOD p < p
                                                                 ==> (a * i) MOD p = (a * j) MOD p \/ (a * i) MOD p + (a * j) MOD p = p)
                                                                ==> coprime (a,p) /\ (a * i == a * j) (mod p) [sufficient27]
                                                                proof
                                                                  (a * i) MOD p = (a * j) MOD p \/ (a * i) MOD p + (a * j) MOD p = p
                                                                  ==> (a * i == a * j) (mod p) [sufficient28]
                                                                  proof
                                                                    (a * i) MOD p = (a * j) MOD p ==> (a * i == a * j) (mod p) [first5] by ASM_MESON_TAC [CONG], part, part2, hyp2, hyp3, part5, part6, part7, part8;
                                                                    (a * i) MOD p + (a * j) MOD p = p ==> (a * i == a * j) (mod p) [second3]
                                                                    proof
                                                                      ((a * i) MOD p + (a * j) MOD p) MOD p = p MOD p
                                                                      ==> (a * i == a * j) (mod p) [sufficient29]
                                                                      proof
                                                                        (a * i + a * j) MOD p = p MOD p ==> (a * i == a * j) (mod p) [sufficient30]
                                                                        proof
                                                                          (a * i + a * j == p) (mod p) ==> (a * i == a * j) (mod p) [sufficient31]
                                                                          proof
                                                                            (p divides a * i + a * j <=> p divides p) ==> (a * i == a * j) (mod p) [sufficient32]
                                                                            proof
                                                                              p divides a \/ p divides i + j ==> (a * i == a * j) (mod p) [sufficient33]
                                                                              proof
                                                                                now [first6]
                                                                                  assume p divides a [hyp6];
                                                                                  thus (a * i == a * j) (mod p) by ASM_MESON_TAC [coprime; DIVIDES_REFL; PRIME_1], part, part2, hyp2, hyp3, part5, part6, part7, part8, hyp6;
                                                                                end;
                                                                                now [second4]
                                                                                  assume p divides i + j [hyp7];
                                                                                  thus (a * i == a * j) (mod p)
                                                                                  proof
                                                                                    2 * r + 1 = p
                                                                                    ==> j <= r
                                                                                    ==> i <= r
                                                                                    ==> p <= i + j
                                                                                    ==> (a * i == a * j) (mod p) [sufficient36] by ARITH_TAC, part, part2, hyp2, part5, part7, hyp7;
                                                                                    p <= i + j ==> (a * i == a * j) (mod p) [sufficient35] by MAP_EVERY UNDISCH_TAC
                                                                                      [parse_term "i:num <= r";
                                                                                      parse_term "j:num <= r";
                                                                                      parse_term "2 * r + 1 = p"], part, part2, hyp2, hyp3, part5, part6, part7, part8, hyp7, sufficient36;
                                                                                    p <= i + j \/ i + j = 0 ==> (a * i == a * j) (mod p) [sufficient34] by ASM_SIMP_TAC [ARITH_RULE (parse_term "1 <= i ==> ~(i + j = 0)")], part, part2, hyp2, hyp3, part5, part6, part7, part8, hyp7, sufficient35;
                                                                                  qed by FIRST_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE)), part, part2, hyp2, hyp3, part5, part6, part7, part8, hyp7, sufficient34;
                                                                                end;
                                                                              qed by STRIP_TAC, part, part2, hyp2, hyp3, part5, part6, part7, part8, first6, second4;
                                                                            qed by ASM_SIMP_TAC [GSYM LEFT_ADD_DISTRIB; PRIME_DIVPROD_EQ; DIVIDES_REFL], part, part2, hyp2, hyp3, part5, part6, part7, part8, sufficient33;
                                                                          qed by DISCH_THEN ((o) MP_TAC (MATCH_MP CONG_DIVIDES)), part, part2, hyp2, hyp3, part5, part6, part7, part8, sufficient32;
                                                                        qed by ASM_SIMP_TAC [GSYM CONG], part, part2, hyp2, hyp3, part5, part6, part7, part8, sufficient31;
                                                                      qed by ASM_SIMP_TAC [MOD_ADD_MOD], part, part2, hyp2, hyp3, part5, part6, part7, part8, sufficient30;
                                                                    qed by DISCH_THEN
                                                                      ((o) ((o) MP_TAC (C AP_THM (parse_term "p:num")))
                                                                         (AP_TERM (parse_term "(MOD)"))), part, part2, hyp2, hyp3, part5, part6, part7, part8, sufficient29;
                                                                  qed by DISCH_THEN (DISJ_CASES_THEN MP_TAC), part, part2, hyp2, hyp3, part5, part6, part7, part8, first5, second3;
                                                                qed by ASM_SIMP_TAC [MOD_LT_EQ; PRIME_IMP_NZ], part, part2, hyp2, hyp3, part5, part6, part7, part8, sufficient28;
                                                              qed by FIRST_X_ASSUM
                                                                ((o) MP_TAC
                                                                   (MATCH_MP
                                                                      (ARITH_RULE
                                                                         (parse_term
                                                                            "(if a then x else p - x) = (if b then y else p - y) ==> x < p /\\ y < p\n        ==> x:num = y \\/ x + y = p")))), part, part2, hyp2, hyp3, part5, part6, part7, part8, part9, sufficient27;
                                                            qed by EXISTS_TAC (parse_term "a:num"), part, part2, hyp2, hyp3, part5, part6, part7, part8, part9, sufficient26;
                                                          qed by MATCH_MP_TAC CONG_MULT_LCANCEL, sufficient25;
                                                        qed by REPEAT
                                                          (thenl_ CONJ_TAC
                                                             [ASM_MESON_TAC [ARITH_RULE (parse_term "i <= r ==> i < 2 * r + 1")];
                                                             ALL_TAC]), part, part2, hyp2, hyp3, part5, part6, part7, part8, part9, sufficient24;
                                                      qed by MATCH_MP_TAC CONG_IMP_EQ, sufficient23;
                                                    qed by REWRITE_TAC [IN_NUMSEG], sufficient22;
                                                  end;
                                                qed by MAP_EVERY X_GEN_TAC [parse_term "i:num"; parse_term "j:num"], part, part2, hyp2, hyp3, sufficient21;
                                              end;
                                              iproduct (1..r)
                                              ((\i. &i) o (\x. if x <= r then x else p - x) o (\x. (a * x) MOD p)) =
                                              iproduct (1..r) (\i. &i)
                                              ==> (iproduct (1..r) (\x. &a) *
                                                   iproduct (1..r) (\x. if r < (a * x) MOD p then -- &1 else &1) *
                                                   iproduct (1..r) (\i. &i) ==
                                                   iproduct (1..r) (\i. &i))
                                                  (mod &p) [second8]
                                              proof
                                                (iproduct (1..r) (\x. &a) *
                                                 iproduct (1..r) (\x. if r < (a * x) MOD p then -- &1 else &1) *
                                                 iproduct (1..r) (\i. &i) ==
                                                 iproduct (1..r)
                                                 ((\i. &i) o (\x. if x <= r then x else p - x) o (\x. (a * x) MOD p)))
                                                (mod &p) [sufficient41]
                                                proof
                                                  (iproduct (1..r)
                                                   (\x. &a * (if r < (a * x) MOD p then -- &1 else &1) * &x) ==
                                                   iproduct (1..r)
                                                   (\x.
                                                        &(if (a * x) MOD p <= r then (a * x) MOD p else p - (a * x) MOD p)))
                                                  (mod &p) [sufficient42]
                                                  proof
                                                    FINITE (1..r) /\
                                                    (forall i.
                                                         i IN 1..r
                                                         ==> ((\x.
                                                                   &a *
                                                                   (if r < (a * x) MOD p then -- (&1 :int) else (&1 :int)) *
                                                                   &x)
                                                              i ==
                                                              (\x.
                                                                   &(if (a * x) MOD p <= r
                                                                     then (a * x) MOD p
                                                                     else p - (a * x) MOD p))
                                                              i)
                                                             (mod &p)) [sufficient43]
                                                    proof
                                                      forall i.
                                                          1 <= i /\ i <= r
                                                          ==> (&a *
                                                               (if r < (a * i) MOD p then -- (&1 :int) else (&1 :int)) *
                                                               &i ==
                                                               &(if (a * i) MOD p <= r
                                                                 then (a * i) MOD p
                                                                 else p - (a * i) MOD p))
                                                              (mod &p) [sufficient44]
                                                      proof
                                                        let i be num;
                                                        assume 1 <= i /\ i <= r [hyp16];
                                                        1 <= i [part10] by MESON_TAC, hyp16;
                                                        i <= r [part11] by MESON_TAC, hyp16;
                                                        (&a * (if (a * i) MOD p <= r then (&1 :int) else -- (&1 :int)) * &i ==
                                                         &(if (a * i) MOD p <= r then (a * i) MOD p else p - (a * i) MOD p))
                                                        (mod &p) [sufficient45]
                                                        proof
                                                          now [first10]
                                                            assume (a * i) MOD p <= r [hyp17];
                                                            thus (&a * (&1 :int) * &i ==
                                                             &(if true then (a * i) MOD p else p - (a * i) MOD p))
                                                            (mod &p)
                                                            proof
                                                              (&a * &i == (&a * &i) rem &p) (mod &p) [sufficient48] by REWRITE_TAC [INT_CONG_RREM; INT_CONG_REFL];
                                                              (((((==) :int->int->(int->int->bool)->bool)
                                                                 (((int_mul :int->int->int) ((int_of_num :num->int) (a :num)))
                                                                  ((int_of_num :num->int) (i :num))))
                                                                ((int_of_num :num->int)
                                                                 ((((MOD) :num->num->num) ((((*) :num->num->num) (a :num)) (i :num)))
                                                                  (p :num))))
                                                               ((int_mod :int->int->int->bool) ((int_of_num :num->int) (p :num)))) [sufficient47] by REWRITE_TAC
                                                                [INTEGER_RULE
                                                                   (parse_term "(--x:int == p - a) (mod p) <=> (x == a) (mod p)");
                                                                GSYM INT_OF_NUM_REM;
                                                                GSYM INT_OF_NUM_MUL], part, part2, hyp2, hyp3, part10, part11, hyp17, sufficient48;
                                                              (&a * (&1 :int) * &i == &((a * i) MOD p)) (mod &p) [sufficient46] by ASM_SIMP_TAC
                                                                [GSYM INT_OF_NUM_SUB;
                                                                MOD_LT_EQ;
                                                                PRIME_IMP_NZ;
                                                                INT_OF_NUM_EQ;
                                                                LT_IMP_LE;
                                                                INT_MUL_LID;
                                                                INT_MUL_LNEG;
                                                                INT_MUL_RNEG], part, part2, hyp2, hyp3, part10, part11, hyp17, sufficient47;
                                                            qed by ASM_REWRITE_TAC [], part, part2, hyp2, hyp3, part10, part11, hyp17, sufficient46;
                                                          end;
                                                          now [second9]
                                                            assume ~((a * i) MOD p <= r) [hyp18];
                                                            thus (&a * -- (&1 :int) * &i ==
                                                             &(if false then (a * i) MOD p else p - (a * i) MOD p))
                                                            (mod &p)
                                                            proof
                                                              (&a * &i == (&a * &i) rem &p) (mod &p) [sufficient51] by REWRITE_TAC [INT_CONG_RREM; INT_CONG_REFL];
                                                              (((((==) :int->int->(int->int->bool)->bool)
                                                                 ((int_neg :int->int)
                                                                  (((int_mul :int->int->int) ((int_of_num :num->int) (a :num)))
                                                                   ((int_of_num :num->int) (i :num)))))
                                                                (((int_sub :int->int->int) ((int_of_num :num->int) (p :num)))
                                                                 ((int_of_num :num->int)
                                                                  ((((MOD) :num->num->num)
                                                                    ((((*) :num->num->num) (a :num)) (i :num))) (p :num)))))
                                                               ((int_mod :int->int->int->bool) ((int_of_num :num->int) (p :num)))) [sufficient50] by REWRITE_TAC
                                                                [INTEGER_RULE
                                                                   (parse_term "(--x:int == p - a) (mod p) <=> (x == a) (mod p)");
                                                                GSYM INT_OF_NUM_REM;
                                                                GSYM INT_OF_NUM_MUL], part, part2, hyp2, hyp3, part10, part11, hyp18, sufficient51;
                                                              (&a * -- (&1 :int) * &i == &(p - (a * i) MOD p)) (mod &p) [sufficient49] by ASM_SIMP_TAC
                                                                [GSYM INT_OF_NUM_SUB;
                                                                MOD_LT_EQ;
                                                                PRIME_IMP_NZ;
                                                                INT_OF_NUM_EQ;
                                                                LT_IMP_LE;
                                                                INT_MUL_LID;
                                                                INT_MUL_LNEG;
                                                                INT_MUL_RNEG], part, part2, hyp2, hyp3, part10, part11, hyp18, sufficient50;
                                                            qed by ASM_REWRITE_TAC [], part, part2, hyp2, hyp3, part10, part11, hyp18, sufficient49;
                                                          end;
                                                        qed by COND_CASES_TAC, part, part2, hyp2, hyp3, part10, part11, first10, second9;
                                                      qed by REWRITE_TAC [COND_SWAP; GSYM NOT_LE], sufficient45;
                                                    qed by REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG], sufficient44;
                                                  qed by MATCH_MP_TAC CONG_IPRODUCT, sufficient43;
                                                qed by SIMP_TAC [GSYM IPRODUCT_MUL; FINITE_NUMSEG; o_DEF], part, part2, hyp2, hyp3, sufficient42;
                                              qed by DISCH_THEN (fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]), part, part2, hyp2, hyp3, sufficient41;
                                            qed by ANTS_TAC, part, part2, hyp2, hyp3, first4, second8;
                                          qed by REWRITE_TAC [o_THM; FINITE_NUMSEG], sufficient20;
                                        qed by MP_TAC
                                          (ISPECL
                                             [parse_term "(\\i. &i):num->int";
                                             parse_term "(\\x. if x <= r then x else p - x) o (\\x. (a * x) MOD p)";
                                             parse_term "1..r"] IPRODUCT_INJECTION), part, part2, hyp2, hyp3, sufficient19;
                                      qed by REWRITE_TAC [IPRODUCT_RESTRICT_SET], sufficient18;
                                    qed by SIMP_TAC [GSYM IPRODUCT_CONST; FINITE_RESTRICT; FINITE_NUMSEG], part, part2, hyp2, hyp3, sufficient17;
                                  qed by GEN_REWRITE_TAC ((o) ((o) ((o) RATOR_CONV LAND_CONV) LAND_CONV) RAND_CONV)
                                    [GSYM CARD_NUMSEG_1], part, part2, hyp2, hyp3, sufficient16;
                                qed by REPEAT CONJ_TAC, part, part2, hyp2, hyp3, branch, branch2, branch3;
                              qed by MATCH_MP_TAC
                                (INTEGER_RULE
                                   (parse_term
                                      "!c:int. x pow 2 = &1 /\\ coprime(p,c) /\\ (a * x * c == c) (mod p)\n            ==> (a == x) (mod p)")), part, part2, hyp2, hyp3, sufficient9;
                            qed by SUBGOAL_THEN (parse_term "(p - 1) DIV 2 = r") SUBST1_TAC, part, part2, hyp2, hyp3, first3, second2;
                          qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] INT_CONG_TRANS), sufficient8;
                        qed by ASM_REWRITE_TAC [], part, part2, hyp2, hyp3, sufficient7;
                      qed by MP_TAC (SPECL [parse_term "a:num"; parse_term "p:num"] JACOBI_EULER), part, part2, hyp2, hyp3, sufficient6;
                    end;
                  qed by MATCH_MP_TAC INT_CONG_IMP_EQ, sufficient5;
                end;
              qed by DISCH_THEN ((o) ASSUME_TAC SYM), part, part2, hyp2, sufficient4;
            qed by REWRITE_TAC [ADD1], sufficient3;
          end;
        qed by X_GEN_TAC (parse_term "r:num"), part, part2, hyp2, sufficient2;
      qed by REWRITE_TAC [ODD_EXISTS; LEFT_IMP_EXISTS_THM], sufficient;
    qed by SUBGOAL_THEN (parse_term "ODD(p)") MP_TAC, part, part2, hyp2, first2, second;
  end;
  now [second10]
    assume ~coprime (a,p) [hyp19];
    thus jacobi (a,p) = &0 by ASM_REWRITE_TAC [JACOBI_EQ_0], hyp19;
  end;
qed by COND_CASES_TAC, part, part2, first, second10;
|miz}));;

let JACOBI_OF_2 = Miz3_inline.prove
 (`!n. jacobi(2,n) = if EVEN n then &0 else --(&1) pow ((n EXP 2 - 1) DIV 8)`,
  ("@binding:Library/jacobi.ml:457:4:JACOBI_OF_2:0", {miz|!(n:num).
    (jacobi:num#num->int) (2,(n:num)) =
    (if (EVEN:num->bool) (n:num)
     then (int_of_num:num->int)0
     else (int_pow:int->num->int)
          ((int_neg:int->int) ((int_of_num:num->int)1))
          (((n:num) EXP 2 - 1) DIV 8)) [1]
proof
  let n be num;
  (EVEN:num->bool) (n:num)
  ==> (jacobi:num#num->int) (2,(n:num)) = (int_of_num:num->int)0 [2]
  proof
    assume (EVEN:num->bool) (n:num) [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [JACOBI_EQ_0; COPRIME_2; GSYM NOT_EVEN]),3;
  ~(EVEN:num->bool) (n:num)
  ==> (jacobi:num#num->int) (2,(n:num)) =
      (int_pow:int->num->int)
      ((int_neg:int->int) ((int_of_num:num->int)1))
      (((n:num) EXP 2 - 1) DIV 8) [4]
  proof
    assume ~(EVEN:num->bool) (n:num) [5];
    !(p:num) (n:num).
        (prime:num->bool) (p:num) /\
        ~((n:num) = 0) /\
        ((ODD:num->bool) (n:num)
         ==> (jacobi:num#num->int) (2,(n:num)) =
             (int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
             (((n:num) EXP 2 - 1) DIV 8))
        ==> (ODD:num->bool) ((p:num) * (n:num))
        ==> (jacobi:num#num->int) (2,(p:num) * (n:num)) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            ((((p:num) * (n:num)) EXP 2 - 1) DIV 8) [6]
    proof
      let p n be num;
      (ODD:num->bool) (n:num)
      ==> (prime:num->bool) (p:num) /\
          ~((n:num) = 0) /\
          ((ODD:num->bool) (n:num)
           ==> (jacobi:num#num->int) (2,(n:num)) =
               (int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
               (((n:num) EXP 2 - 1) DIV 8))
      ==> (ODD:num->bool) ((p:num) * (n:num))
      ==> (jacobi:num#num->int) (2,(p:num) * (n:num)) =
          (int_pow:int->num->int)
          ((int_neg:int->int) ((int_of_num:num->int)1))
          ((((p:num) * (n:num)) EXP 2 - 1) DIV 8) [7]
      proof
        assume (ODD:num->bool) (n:num) [8];
        (p:num) = 2
        ==> (prime:num->bool) (p:num) /\
            ~((n:num) = 0) /\
            (jacobi:num#num->int) (2,(n:num)) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            (((n:num) EXP 2 - 1) DIV 8)
        ==> (ODD:num->bool) (p:num)
        ==> (jacobi:num#num->int) (2,(p:num) * (n:num)) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            ((((p:num) * (n:num)) EXP 2 - 1) DIV 8) [9]
        proof
          assume (p:num) = 2 [10];
        qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ARITH]),8,10;
        ~((p:num) = 2)
        ==> (prime:num->bool) (p:num) /\
            ~((n:num) = 0) /\
            (jacobi:num#num->int) (2,(n:num)) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            (((n:num) EXP 2 - 1) DIV 8)
        ==> (ODD:num->bool) (p:num)
        ==> (jacobi:num#num->int) (2,(p:num) * (n:num)) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            ((((p:num) * (n:num)) EXP 2 - 1) DIV 8) [11]
        proof
          assume ~((p:num) = 2) [12];
          (ODD:num->bool) (p:num)
          ==> (jacobi:num#num->int) (2,(n:num)) =
              (int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
              (((n:num) EXP 2 - 1) DIV 8)
          ==> ~((n:num) = 0)
          ==> (prime:num->bool) (p:num)
          ==> (jacobi:num#num->int) (2,(p:num) * (n:num)) =
              (int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
              ((((p:num) * (n:num)) EXP 2 - 1) DIV 8) [13]
          proof
            assume (ODD:num->bool) (p:num) [14];
            assume (jacobi:num#num->int) (2,(n:num)) =
                   (int_pow:int->num->int)
                   ((int_neg:int->int) ((int_of_num:num->int)1))
                   (((n:num) EXP 2 - 1) DIV 8) [15];
            assume ~((n:num) = 0) [16];
            assume (prime:num->bool) (p:num) [17];
            !(t:num).
                (p:num) = 2 * (t:num) + 1
                ==> (EVEN:num->bool)
                    (((p:num) - 1) DIV 2 DIV 2 +
                     (((p:num) - 1) DIV 2) MOD 2) =
                    (EVEN:num->bool) (((p:num) EXP 2 - 1) DIV 8) [18]
            proof
              let t be num;
              !(q:num).
                  (t:num) = 2 * (q:num) \/ (t:num) = 2 * (q:num) + 1
                  ==> (EVEN:num->bool) ((t:num) DIV 2 + (t:num) MOD 2) =
                      (EVEN:num->bool)
                      (((t:num) EXP 2 + (t:num)) DIV 2) [19]
              proof
                let q be num;
                (t:num) = 2 * (q:num)
                ==> (EVEN:num->bool) ((t:num) DIV 2 + (t:num) MOD 2) =
                    (EVEN:num->bool) (((t:num) EXP 2 + (t:num)) DIV 2) [20]
                proof
                  assume (t:num) = 2 * (q:num) [21];
                  (EVEN:num->bool) ((q:num) + 0) =
                  (EVEN:num->bool) (2 * (q:num) * (q:num) + (q:num)) [22]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [EVEN_ADD; EVEN_MULT; ARITH]),8,12,17,16,15,21;
                  (EVEN:num->bool) ((q:num) + 0) =
                  (EVEN:num->bool)
                  ((2 * (q:num)) EXP 2 DIV 2 + (q:num)) [23]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "((2 * q) EXP 2) DIV 2 = 2 * q * q")]),8,12,17,16,15,21,22;
                  (EVEN:num->bool)
                  ((2 * (q:num)) DIV 2 + (2 * (q:num)) MOD 2) =
                  (EVEN:num->bool)
                  (((2 * (q:num)) EXP 2 + 2 * (q:num)) DIV 2) [24]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [MOD_MULT_ADD; DIV_MULT_ADD; ARITH_EQ; DIV_MULT; MOD_MULT]),8,12,17,16,15,21,23;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,12,17,16,15,21,24;
                (t:num) = 2 * (q:num) + 1
                ==> (EVEN:num->bool) ((t:num) DIV 2 + (t:num) MOD 2) =
                    (EVEN:num->bool) (((t:num) EXP 2 + (t:num)) DIV 2) [25]
                proof
                  assume (t:num) = 2 * (q:num) + 1 [26];
                  ~(EVEN:num->bool) (q:num) =
                  (EVEN:num->bool)
                  (2 * (q:num) EXP 2 + 3 * (q:num) + 1) [27]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [EVEN_ADD; EVEN_MULT; EVEN_EXP; ARITH]),8,12,17,16,15,26;
                  ~(EVEN:num->bool) (q:num) =
                  (EVEN:num->bool)
                  (((2 * (q:num) + 1) EXP 2 + 2 * (q:num) + 1) DIV 2) [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE
     (parse_term
        "((2 * q + 1) EXP 2 + 2 * q + 1) DIV 2 =\n    2 * q EXP 2 + 3 * q + 1")]),8,12,17,16,15,26,27;
                  (EVEN:num->bool) (((q:num) + 0) + 1) =
                  (EVEN:num->bool)
                  (((2 * (q:num) + 1) EXP 2 + 2 * (q:num) + 1) DIV 2) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EVEN_ADD; EVEN_MULT; ARITH]),8,12,17,16,15,26,28;
                  (EVEN:num->bool) (((q:num) + 1 DIV 2) + 1 MOD 2) =
                  (EVEN:num->bool)
                  (((2 * (q:num) + 1) EXP 2 + 2 * (q:num) + 1) DIV 2) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),8,12,17,16,15,26,29;
                  (EVEN:num->bool)
                  ((2 * (q:num) + 1) DIV 2 + (2 * (q:num) + 1) MOD 2) =
                  (EVEN:num->bool)
                  (((2 * (q:num) + 1) EXP 2 + 2 * (q:num) + 1) DIV 2) [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [MOD_MULT_ADD; DIV_MULT_ADD; ARITH_EQ; DIV_MULT; MOD_MULT]),8,12,17,16,15,26,30;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,12,17,16,15,26,31;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (STRIP_TAC),8,12,17,16,15,20,25;
              !(m:num).
                  (t:num) = 2 * (m:num) \/ (t:num) = 2 * (m:num) + 1
                  ==> (EVEN:num->bool) ((t:num) DIV 2 + (t:num) MOD 2) =
                      (EVEN:num->bool)
                      (((t:num) EXP 2 + (t:num)) DIV 2) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:num")),8,12,17,16,15,19;
              (?(m:num). (t:num) = 2 * (m:num)) \/
              (?(m:num). (t:num) = (SUC:num->num) (2 * (m:num)))
              ==> (EVEN:num->bool) ((t:num) DIV 2 + (t:num) MOD 2) =
                  (EVEN:num->bool) (((t:num) EXP 2 + (t:num)) DIV 2) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD1; OR_EXISTS_THM; LEFT_IMP_EXISTS_THM]),8,12,17,16,15,32;
              (EVEN:num->bool) ((t:num) DIV 2 + (t:num) MOD 2) =
              (EVEN:num->bool) (((t:num) EXP 2 + (t:num)) DIV 2) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (SPEC (parse_term "t:num")
     (REWRITE_RULE [EVEN_EXISTS; ODD_EXISTS] EVEN_OR_ODD))),8,12,17,16,15,33;
              (EVEN:num->bool) ((t:num) DIV 2 + (t:num) MOD 2) =
              (EVEN:num->bool) (((2 * (t:num) + 1) EXP 2 - 1) DIV 8) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE
     (parse_term "((2 * n + 1) EXP 2 - 1) DIV 8 = (n EXP 2 + n) DIV 2")]),8,12,17,16,15,34;
              (EVEN:num->bool)
              (((2 * (t:num) + 1) - 1) DIV 2 DIV 2 +
               (((2 * (t:num) + 1) - 1) DIV 2) MOD 2) =
              (EVEN:num->bool) (((2 * (t:num) + 1) EXP 2 - 1) DIV 8) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [ADD_SUB; DIV_MULT; ARITH_EQ]),8,12,17,16,15,35;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),8,12,17,16,15,36;
            !(m:num).
                (p:num) = 2 * (m:num) + 1
                ==> (EVEN:num->bool)
                    (((p:num) - 1) DIV 2 DIV 2 +
                     (((p:num) - 1) DIV 2) MOD 2) =
                    (EVEN:num->bool) (((p:num) EXP 2 - 1) DIV 8) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "t:num")),8,12,17,16,15,18;
            (ODD:num->bool) (p:num)
            ==> (EVEN:num->bool)
                (((p:num) - 1) DIV 2 DIV 2 +
                 (((p:num) - 1) DIV 2) MOD 2) =
                (EVEN:num->bool) (((p:num) EXP 2 - 1) DIV 8) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ODD_EXISTS; ADD1; LEFT_IMP_EXISTS_THM]),8,12,17,16,15,37;
            (EVEN:num->bool)
            (((p:num) - 1) DIV 2 DIV 2 + (((p:num) - 1) DIV 2) MOD 2) =
            (EVEN:num->bool) (((p:num) EXP 2 - 1) DIV 8) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "ODD p")),8,12,17,16,15,14,38;
            (EVEN:num->bool)
            ((((p:num) - 1) DIV 2 + 1) -
             (((p:num) - 1) DIV 2 DIV 2 + 1)) =
            (EVEN:num->bool) (((p:num) EXP 2 - 1) DIV 8) [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "(n + 1) - (n DIV 2 + 1) = n DIV 2 + n MOD 2")]),8,12,17,16,15,14,39;
            ((=):bool->bool->bool)
            ((EVEN:num->bool)
            ((((p:num) - 1) DIV 2 + 1) -
             (((p:num) - 1) DIV 2 DIV 2 + 1))) =
            ((=):bool->bool->bool)
            ((EVEN:num->bool) (((p:num) EXP 2 - 1) DIV 8)) [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),8,12,17,16,15,14,40;
            ((EVEN:num->bool)
             ((((p:num) - 1) DIV 2 + 1) -
              (((p:num) - 1) DIV 2 DIV 2 + 1)) =
             (EVEN:num->bool) (((n:num) EXP 2 - 1) DIV 8)) =
            (EVEN:num->bool) (((p:num) EXP 2 - 1) DIV 8) =
            (EVEN:num->bool) (((n:num) EXP 2 - 1) DIV 8) [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),8,12,17,16,15,14,41;
            (EVEN:num->bool)
            ((((p:num) - 1) DIV 2 + 1) -
             (((p:num) - 1) DIV 2 DIV 2 + 1) +
             ((n:num) EXP 2 - 1) DIV 8) =
            (EVEN:num->bool) ((((p:num) * (n:num)) EXP 2 - 1) DIV 8) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma0 =\n  prove\n    ((parse_term \"!n. ODD n ==> 8 divides (n EXP 2 - 1)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_ GEN_TAC\n                           (REWRITE_TAC\n                              [ODD_EXISTS; ADD1; LEFT_IMP_EXISTS_THM]))\n                        (X_GEN_TAC (parse_term \"m:num\")))\n                     (DISCH_THEN SUBST1_TAC))\n                  (REWRITE_TAC\n                     [ARITH_RULE\n                        (parse_term\n                           \"(2 * n + 1) EXP 2 - 1 = 4 * (n EXP 2 + n)\")]))\n               (REWRITE_TAC [ARITH_RULE (parse_term \"8 = 4 * 2\")]))\n            (MATCH_MP_TAC DIVIDES_MUL_L))\n         (REWRITE_TAC [DIVIDES_2; EVEN_ADD; EVEN_EXP; ARITH_EQ]))) in\nlet lemma1 =\n  prove\n    ((parse_term\n        \"!m n. ODD m /\\\\ ODD n\\n           ==> (EVEN(((m * n) EXP 2 - 1) DIV 8) <=>\\n                EVEN((m EXP 2 - 1) DIV 8 + (n EXP 2 - 1) DIV 8))\"),\n      (thenl_\n         (then_\n            (then_\n               (then_ (REPEAT STRIP_TAC)\n                  (ASM_SIMP_TAC [GSYM DIV_ADD; lemma0; GSYM DIVIDES_2]))\n               (ASM_SIMP_TAC\n                  [DIVIDES_DIVIDES_DIV; lemma0; ODD_MULT; DIVIDES_ADD]))\n            (SUBGOAL_THEN\n               (parse_term\n                  \"(m * n) EXP 2 - 1 =\\n      (m EXP 2 - 1) * (n EXP 2 - 1) + (m EXP 2 - 1) + (n EXP 2 - 1)\")\n               SUBST1_TAC))\n         [then_\n            (ASM_SIMP_TAC\n               [GSYM INT_OF_NUM_EQ;\n               GSYM INT_OF_NUM_ADD;\n               GSYM INT_OF_NUM_MUL;\n               GSYM INT_OF_NUM_SUB;\n               LE_1;\n               MULT_EQ_0;\n               EXP_2;\n               MESON [ODD] (parse_term \"ODD n ==> ~(n = 0)\")]) INT_ARITH_TAC;\n         then_\n           (then_\n              (then_\n                 (MATCH_MP_TAC\n                    (NUMBER_RULE\n                       (parse_term\n                          \"(d:num) divides a ==> (d divides (a + b) <=> d divides b)\")))\n                 (MATCH_MP_TAC\n                    (NUMBER_RULE\n                       (parse_term\n                          \"e divides d /\\\\ d divides a /\\\\ d divides b\\n        ==> d * e divides a * b\"))))\n              (ASM_SIMP_TAC [lemma0])) (REWRITE_TAC [DIVIDES_2; ARITH])])) in\nASM_SIMP_TAC [EVEN_ADD; lemma1]"),8,12,17,16,15,14,42;
            (COND:bool->int->int->int)
            ((EVEN:num->bool)
            ((((p:num) - 1) DIV 2 + 1) -
             (((p:num) - 1) DIV 2 DIV 2 + 1) +
             ((n:num) EXP 2 - 1) DIV 8)) =
            (COND:bool->int->int->int)
            ((EVEN:num->bool) ((((p:num) * (n:num)) EXP 2 - 1) DIV 8)) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),8,12,17,16,15,14,43;
            (COND:bool->int->int->int)
            ((EVEN:num->bool)
            ((((p:num) - 1) DIV 2 + 1) -
             (((p:num) - 1) DIV 2 DIV 2 + 1) +
             ((n:num) EXP 2 - 1) DIV 8))
            ((int_of_num:num->int)1) =
            (COND:bool->int->int->int)
            ((EVEN:num->bool) ((((p:num) * (n:num)) EXP 2 - 1) DIV 8))
            ((int_of_num:num->int)1) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),8,12,17,16,15,14,44;
            (if (EVEN:num->bool)
                ((((p:num) - 1) DIV 2 + 1) -
                 (((p:num) - 1) DIV 2 DIV 2 + 1) +
                 ((n:num) EXP 2 - 1) DIV 8)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1)) =
            (if (EVEN:num->bool)
                ((((p:num) * (n:num)) EXP 2 - 1) DIV 8)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1)) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),8,12,17,16,15,14,45;
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            ((((p:num) - 1) DIV 2 + 1) -
             (((p:num) - 1) DIV 2 DIV 2 + 1) +
             ((n:num) EXP 2 - 1) DIV 8) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            ((((p:num) * (n:num)) EXP 2 - 1) DIV 8) [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_POW_NEG; INT_POW_ONE]),8,12,17,16,15,14,46;
            (int_mul:int->int->int)
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            ((((p:num) - 1) DIV 2 + 1) -
             (((p:num) - 1) DIV 2 DIV 2 + 1)))
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            (((n:num) EXP 2 - 1) DIV 8)) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            ((((p:num) * (n:num)) EXP 2 - 1) DIV 8) [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INT_POW_ADD]),8,12,17,16,15,14,47;
            (int_mul:int->int->int)
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            ((CARD:(num->bool)->num)
            {(x:num) | ((p:num) - 1) DIV 2 DIV 2 + 1 <= (x:num) /\
                       (x:num) <= ((p:num) - 1) DIV 2}))
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            (((n:num) EXP 2 - 1) DIV 8)) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            ((((p:num) * (n:num)) EXP 2 - 1) DIV 8) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM numseg; CARD_NUMSEG]),8,12,17,16,15,14,48;
            (int_mul:int->int->int)
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            ((CARD:(num->bool)->num)
            {(x:num) | ~(1 <= (x:num) /\ (x:num) <= ((p:num) - 1) DIV 2
                         ==> ~(((p:num) - 1) DIV 2 < 2 * (x:num)))}))
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            (((n:num) EXP 2 - 1) DIV 8)) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            ((((p:num) * (n:num)) EXP 2 - 1) DIV 8) [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [NOT_IMP;
  ARITH_RULE
    (parse_term
       "(1 <= x /\\ x <= b) /\\ c < 2 * x <=> c DIV 2 + 1 <= x /\\ x <= b")]),8,12,17,16,15,14,49;
            (int_mul:int->int->int)
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            ((CARD:(num->bool)->num)
            {(x:num) | ~(1 <= (x:num) /\ (x:num) <= ((p:num) - 1) DIV 2
                         ==> ~(((p:num) - 1) DIV 2 <
                               (2 * (x:num)) MOD (p:num)))}))
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            (((n:num) EXP 2 - 1) DIV 8)) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            ((((p:num) * (n:num)) EXP 2 - 1) DIV 8) [51]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [PRIME_IMP_NZ;
  MOD_LT;
  ARITH_RULE (parse_term "1 <= x /\\ x <= (p - 1) DIV 2 ==> 2 * x < p")]),8,12,17,16,15,14,50;
            (int_mul:int->int->int)
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            ((CARD:(num->bool)->num)
            {(x:num) | (1 <= (x:num) /\ (x:num) <= ((p:num) - 1) DIV 2) /\
                       ((p:num) - 1) DIV 2 < (2 * (x:num)) MOD (p:num)}))
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            (((n:num) EXP 2 - 1) DIV 8)) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            ((((p:num) * (n:num)) EXP 2 - 1) DIV 8) [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(p /\\ q) /\\ r <=> ~(p /\\ q ==> ~r)")]),8,12,17,16,15,14,51;
            (int_mul:int->int->int) ((jacobi:num#num->int) (2,(p:num)))
            ((jacobi:num#num->int) (2,(n:num))) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            ((((p:num) * (n:num)) EXP 2 - 1) DIV 8) [53]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [JACOBI_GAUSS_LEMMA; COPRIME_2; IN_NUMSEG]),8,12,17,16,15,14,52;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [JACOBI_RMUL]),8,12,17,16,15,14,53;
          (prime:num->bool) (p:num) /\
          ~((n:num) = 0) /\
          (jacobi:num#num->int) (2,(n:num)) =
          (int_pow:int->num->int)
          ((int_neg:int->int) ((int_of_num:num->int)1))
          (((n:num) EXP 2 - 1) DIV 8)
          ==> (ODD:num->bool) (p:num)
          ==> (jacobi:num#num->int) (2,(p:num) * (n:num)) =
              (int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
              ((((p:num) * (n:num)) EXP 2 - 1) DIV 8) [54]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),8,12,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ARITH]),8,12,54;
        (prime:num->bool) (p:num) /\
        ~((n:num) = 0) /\
        (jacobi:num#num->int) (2,(n:num)) =
        (int_pow:int->num->int)
        ((int_neg:int->int) ((int_of_num:num->int)1))
        (((n:num) EXP 2 - 1) DIV 8)
        ==> (ODD:num->bool) (p:num)
        ==> (jacobi:num#num->int) (2,(p:num) * (n:num)) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            ((((p:num) * (n:num)) EXP 2 - 1) DIV 8) [55]
          by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 2")),8,9,11;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ODD_MULT]),8,55;
      ~(ODD:num->bool) (n:num)
      ==> (prime:num->bool) (p:num) /\
          ~((n:num) = 0) /\
          ((ODD:num->bool) (n:num)
           ==> (jacobi:num#num->int) (2,(n:num)) =
               (int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
               (((n:num) EXP 2 - 1) DIV 8))
      ==> (ODD:num->bool) ((p:num) * (n:num))
      ==> (jacobi:num#num->int) (2,(p:num) * (n:num)) =
          (int_pow:int->num->int)
          ((int_neg:int->int) ((int_of_num:num->int)1))
          ((((p:num) * (n:num)) EXP 2 - 1) DIV 8) [56]
      proof
        assume ~(ODD:num->bool) (n:num) [57];
      qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ODD_MULT]),57;
    qed
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "ODD n")),7,56;
    (int_of_num:num->int)1 =
    (int_pow:int->num->int)
    ((int_neg:int->int) ((int_of_num:num->int)1))
    0 /\
    (!(p:num) (n:num).
         (prime:num->bool) (p:num) /\
         ~((n:num) = 0) /\
         ((ODD:num->bool) (n:num)
          ==> (jacobi:num#num->int) (2,(n:num)) =
              (int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
              (((n:num) EXP 2 - 1) DIV 8))
         ==> (ODD:num->bool) ((p:num) * (n:num))
         ==> (jacobi:num#num->int) (2,(p:num) * (n:num)) =
             (int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
             ((((p:num) * (n:num)) EXP 2 - 1) DIV 8)) [58]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC INT_REDUCE_CONV),6;
    (jacobi:num#num->int) (2,1) =
    (int_pow:int->num->int)
    ((int_neg:int->int) ((int_of_num:num->int)1))
    0 /\
    (!(p:num) (n:num).
         (prime:num->bool) (p:num) /\
         ~((n:num) = 0) /\
         ((ODD:num->bool) (n:num)
          ==> (jacobi:num#num->int) (2,(n:num)) =
              (int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
              (((n:num) EXP 2 - 1) DIV 8))
         ==> (ODD:num->bool) ((p:num) * (n:num))
         ==> (jacobi:num#num->int) (2,(p:num) * (n:num)) =
             (int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
             ((((p:num) * (n:num)) EXP 2 - 1) DIV 8)) [59]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [JACOBI_1]),58;
    ((ODD:num->bool) 0
     ==> (jacobi:num#num->int) (2,0) =
         (int_pow:int->num->int)
         ((int_neg:int->int) ((int_of_num:num->int)1))
         ((0 EXP 2 - 1) DIV 8)) /\
    ((ODD:num->bool) 1
     ==> (jacobi:num#num->int) (2,1) =
         (int_pow:int->num->int)
         ((int_neg:int->int) ((int_of_num:num->int)1))
         ((1 EXP 2 - 1) DIV 8)) /\
    (!(p:num) (n:num).
         (prime:num->bool) (p:num) /\
         ~((n:num) = 0) /\
         ((ODD:num->bool) (n:num)
          ==> (jacobi:num#num->int) (2,(n:num)) =
              (int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
              (((n:num) EXP 2 - 1) DIV 8))
         ==> (ODD:num->bool) ((p:num) * (n:num))
         ==> (jacobi:num#num->int) (2,(p:num) * (n:num)) =
             (int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
             ((((p:num) * (n:num)) EXP 2 - 1) DIV 8)) [60]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),59;
    !(n:num).
        (ODD:num->bool) (n:num)
        ==> (jacobi:num#num->int) (2,(n:num)) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            (((n:num) EXP 2 - 1) DIV 8) [61]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC PRIME_FACTOR_INDUCT),60;
    (ODD:num->bool) (n:num)
    ==> (jacobi:num#num->int) (2,(n:num)) =
        (int_pow:int->num->int)
        ((int_neg:int->int) ((int_of_num:num->int)1))
        (((n:num) EXP 2 - 1) DIV 8) [62]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),61;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_EVEN]))),5,62;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
|miz}));;

let JACOBI_OF_2_CASES = Miz3_inline.prove
 (`!n. jacobi(2,n) =
       if EVEN n then &0
       else if (n == 1) (mod 8) \/ (n == 7) (mod 8) then &1 else --(&1)`,
  ("@binding:Library/jacobi.ml:525:4:JACOBI_OF_2_CASES:0", {miz|!(n:num). (jacobi (2,n) =
(if EVEN n
 then &0
 else if (n == 1) (mod 8) \/ (n == 7) (mod 8) then &1 else -- &1))
proof
  let n be num;
  (if EVEN n then (&0 :int) else -- &1 pow ((n EXP 2 - 1) DIV 8)) =
  (if EVEN n
   then (&0 :int)
   else if (n == 1) (mod 8) \/ (n == 7) (mod 8) then &1 else -- &1) [sufficient]
  proof
    (&0 :int) =
    (if true
     then (&0 :int)
     else if (n == 1) (mod 8) \/ (n == 7) (mod 8) then &1 else -- &1) [first] by REWRITE_TAC [];
    now [second]
      assume ~EVEN n [hyp2];
      thus -- (&1 :int) pow ((n EXP 2 - 1) DIV 8) =
      (if false
       then &0
       else if (n == 1) (mod 8) \/ (n == 7) (mod 8)
            then (&1 :int)
            else -- (&1 :int))
      proof
        -- (&1 :int) pow ((n EXP 2 - 1) DIV 8) =
        (if (n == 1) (mod 8) \/ (n == 7) (mod 8)
         then (&1 :int)
         else -- (&1 :int)) [sufficient2]
        proof
          ODD n
          ==> -- (&1 :int) pow ((n EXP 2 - 1) DIV 8) =
              (if (n == 1) (mod 8) \/ (n == 7) (mod 8)
               then (&1 :int)
               else -- (&1 :int)) [sufficient3]
          proof
            forall m.
                n = 2 * m + 1
                ==> -- (&1 :int) pow (((2 * m + 1) EXP 2 - 1) DIV 8) =
                    (if (2 * m + 1 == 1) (mod 8) \/ (2 * m + 1 == 7) (mod 8)
                     then (&1 :int)
                     else -- (&1 :int)) [sufficient4]
            proof
              forall m.
                  n = 2 * m + 1
                  ==> -- (&1 :int) pow ((m * (m + 1)) DIV 2) =
                      (if (2 * m + 1 == 1) (mod 8) \/ (2 * m + 1 == 7) (mod 8)
                       then (&1 :int)
                       else -- (&1 :int)) [sufficient5]
              proof
                let m be num;
                -- (&1 :int) pow ((m * (m + 1)) DIV 2) =
                (if (2 * m + 1 == 1) (mod 8) \/ (2 * m + 1 == 7) (mod 8)
                 then (&1 :int)
                 else -- (&1 :int)) [sufficient6]
                proof
                  -- (&1 :int) pow ((m * (m + 1)) DIV 2) =
                  (if (2 * m == 0) (mod 8) \/ (2 * m + 1 == 7) (mod 8)
                   then (&1 :int)
                   else -- (&1 :int)) [sufficient7]
                  proof
                    -- (&1 :int) pow ((m * (m + 1)) DIV 2) =
                    (if (2 * m == 0) (mod 8) \/ (2 * m == 6) (mod 8)
                     then (&1 :int)
                     else -- (&1 :int)) [sufficient8]
                    proof
                      (if EVEN ((m * (m + 1)) DIV 2) then (&1 :int) else -- (&1 :int)) =
                      (if (2 * m == 0) (mod 8) \/ (2 * m == 6) (mod 8)
                       then (&1 :int)
                       else -- (&1 :int)) [sufficient9]
                      proof
                        COND (EVEN ((m * (m + 1)) DIV 2)) (&1 :int) =
                        COND ((2 * m == 0) (mod 8) \/ (2 * m == 6) (mod 8)) (&1 :int) [sufficient10]
                        proof
                          (COND :bool->int->int->int) (EVEN ((m * (m + 1)) DIV 2)) =
                          (COND :bool->int->int->int)
                          ((2 * m == 0) (mod 8) \/ (2 * m == 6) (mod 8)) [sufficient11]
                          proof
                            EVEN ((m * (m + 1)) DIV 2) <=>
                            (2 * m == 0) (mod 8) \/ (2 * m == 6) (mod 8) [sufficient12]
                            proof
                              (exists m'. m = 2 * m') \/ (exists m'. m = 2 * m' + 1)
                              ==> (EVEN ((m * (m + 1)) DIV 2) <=>
                                   (2 * m == 0) (mod 8) \/ (2 * m == 6) (mod 8)) [sufficient13]
                              proof
                                now [first2]
                                  let p be num;
                                  thus EVEN (((2 * p) * (2 * p + 1)) DIV 2) <=>
                                  (2 * 2 * p == 0) (mod 8) \/ (2 * 2 * p == 6) (mod 8)
                                  proof
                                    forall k.
                                        k < 8
                                        ==> ((4 * k * (2 * k + 1)) MOD 8 = 0 <=>
                                             (2 * 2 * k) MOD 8 = 0 \/ (2 * 2 * k) MOD 8 = 6) [sufficient23] by (CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);
                                    p MOD 8 < 8
                                    ==> ((4 * p MOD 8 * (2 * p MOD 8 + 1)) MOD 8 = 0 <=>
                                         (2 * 2 * p MOD 8) MOD 8 = 0 \/ (2 * 2 * p MOD 8) MOD 8 = 6) [sufficient22] by SPEC_TAC ((parse_term "p MOD 8"), (parse_term "k:num")), sufficient23;
                                    (4 * p MOD 8 * (2 * p MOD 8 + 1)) MOD 8 = 0 <=>
                                    (2 * 2 * p MOD 8) MOD 8 = 0 \/ (2 * 2 * p MOD 8) MOD 8 = 6 [sufficient21] by MP_TAC (ARITH_RULE (parse_term "p MOD 8 < 8")), sufficient22;
                                    (4 * p * (2 * p + 1)) MOD 8 = 0 <=>
                                    (2 * 2 * p) MOD 8 = 0 \/ (2 * 2 * p) MOD 8 = 6 [sufficient20] by thenl_
                                      (W
                                         (fun (asl, w) ->
                                            SUBGOAL_THEN
                                              (subst [((parse_term "p MOD 8"), (parse_term "p:num"))] w) MP_TAC))
                                      [ALL_TAC;
                                      then_
                                        (then_
                                           (then_
                                              (then_
                                                 (thenl_ (then_ (MATCH_MP_TAC EQ_IMP) BINOP_TAC)
                                                    [ALL_TAC; BINOP_TAC]) AP_THM_TAC) AP_TERM_TAC)
                                           (REWRITE_TAC [GSYM CONG]))
                                        (REPEAT
                                           (then_
                                              (then_ (orelse_ (MATCH_MP_TAC CONG_ADD) (MATCH_MP_TAC CONG_MULT))
                                                 (REPEAT CONJ_TAC)) (REWRITE_TAC [CONG_REFL; CONG_LMOD])))], sufficient21;
                                    (4 * p * (2 * p + 1)) MOD 8 = 0 <=>
                                    (2 * 2 * p) MOD 8 = 0 MOD 8 \/ (2 * 2 * p) MOD 8 = 6 MOD 8 [sufficient19] by CONV_TAC NUM_REDUCE_CONV, sufficient20;
                                    8 divides 4 * p * (2 * p + 1) <=>
                                    (2 * 2 * p == 0) (mod 8) \/ (2 * 2 * p == 6) (mod 8) [sufficient18] by REWRITE_TAC [DIVIDES_MOD; CONG], sufficient19;
                                    (forall n. 8 divides 4 * n <=> 2 divides n)
                                    ==> (2 divides p * (2 * p + 1) <=>
                                         (2 * 2 * p == 0) (mod 8) \/ (2 * 2 * p == 6) (mod 8)) [sufficient17] by DISCH_THEN (fun th -> REWRITE_TAC [GSYM th]), sufficient18;
                                    (forall n. ~(4 = 0) ==> (4 * 2 divides 4 * n <=> 2 divides n))
                                    ==> (2 divides p * (2 * p + 1) <=>
                                         (2 * 2 * p == 0) (mod 8) \/ (2 * 2 * p == 6) (mod 8)) [sufficient16] by CONV_TAC NUM_REDUCE_CONV, sufficient17;
                                    (forall n. ~(4 = 0) ==> (4 * 2 divides 4 * n <=> 2 divides n))
                                    ==> (EVEN (p * (2 * p + 1)) <=>
                                         (2 * 2 * p == 0) (mod 8) \/ (2 * 2 * p == 6) (mod 8)) [sufficient15] by REWRITE_TAC [GSYM DIVIDES_2], sufficient16;
                                    EVEN (p * (2 * p + 1)) <=>
                                    (2 * 2 * p == 0) (mod 8) \/ (2 * 2 * p == 6) (mod 8) [sufficient14] by MP_TAC
                                      (GEN (parse_term "n:num")
                                         (SPECL [parse_term "2"; parse_term "n:num"; parse_term "4"]
                                            DIVIDES_LMUL2_EQ)), sufficient15;
                                  qed by REWRITE_TAC
                                    [ARITH_RULE (parse_term "((2 * p) * (2 * p + 1)) DIV 2 = p * (2 * p + 1)")], sufficient14;
                                end;
                                now [second2]
                                  let p be num;
                                  thus EVEN (((2 * p + 1) * ((2 * p + 1) + 1)) DIV 2) <=>
                                  (2 * (2 * p + 1) == 0) (mod 8) \/ (2 * (2 * p + 1) == 6) (mod 8)
                                  proof
                                    forall k.
                                        k < 8
                                        ==> ((4 * (k + 1) * (2 * k + 1)) MOD 8 = 0 <=>
                                             (2 * (2 * k + 1)) MOD 8 = 0 \/ (2 * (2 * k + 1)) MOD 8 = 6) [sufficient33] by (CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);
                                    p MOD 8 < 8
                                    ==> ((4 * (p MOD 8 + 1) * (2 * p MOD 8 + 1)) MOD 8 = 0 <=>
                                         (2 * (2 * p MOD 8 + 1)) MOD 8 = 0 \/
                                         (2 * (2 * p MOD 8 + 1)) MOD 8 = 6) [sufficient32] by SPEC_TAC ((parse_term "p MOD 8"), (parse_term "k:num")), sufficient33;
                                    (4 * (p MOD 8 + 1) * (2 * p MOD 8 + 1)) MOD 8 = 0 <=>
                                    (2 * (2 * p MOD 8 + 1)) MOD 8 = 0 \/ (2 * (2 * p MOD 8 + 1)) MOD 8 = 6 [sufficient31] by MP_TAC (ARITH_RULE (parse_term "p MOD 8 < 8")), sufficient32;
                                    (4 * (p + 1) * (2 * p + 1)) MOD 8 = 0 <=>
                                    (2 * (2 * p + 1)) MOD 8 = 0 \/ (2 * (2 * p + 1)) MOD 8 = 6 [sufficient30] by thenl_
                                      (W
                                         (fun (asl, w) ->
                                            SUBGOAL_THEN
                                              (subst [((parse_term "p MOD 8"), (parse_term "p:num"))] w) MP_TAC))
                                      [ALL_TAC;
                                      then_
                                        (then_
                                           (then_
                                              (then_
                                                 (thenl_ (then_ (MATCH_MP_TAC EQ_IMP) BINOP_TAC)
                                                    [ALL_TAC; BINOP_TAC]) AP_THM_TAC) AP_TERM_TAC)
                                           (REWRITE_TAC [GSYM CONG]))
                                        (REPEAT
                                           (then_
                                              (then_ (orelse_ (MATCH_MP_TAC CONG_ADD) (MATCH_MP_TAC CONG_MULT))
                                                 (REPEAT CONJ_TAC)) (REWRITE_TAC [CONG_REFL; CONG_LMOD])))], sufficient31;
                                    (4 * (p + 1) * (2 * p + 1)) MOD 8 = 0 <=>
                                    (2 * (2 * p + 1)) MOD 8 = 0 MOD 8 \/ (2 * (2 * p + 1)) MOD 8 = 6 MOD 8 [sufficient29] by CONV_TAC NUM_REDUCE_CONV, sufficient30;
                                    8 divides 4 * (p + 1) * (2 * p + 1) <=>
                                    (2 * (2 * p + 1) == 0) (mod 8) \/ (2 * (2 * p + 1) == 6) (mod 8) [sufficient28] by REWRITE_TAC [DIVIDES_MOD; CONG], sufficient29;
                                    (forall n. 8 divides 4 * n <=> 2 divides n)
                                    ==> (2 divides (p + 1) * (2 * p + 1) <=>
                                         (2 * (2 * p + 1) == 0) (mod 8) \/ (2 * (2 * p + 1) == 6) (mod 8)) [sufficient27] by DISCH_THEN (fun th -> REWRITE_TAC [GSYM th]), sufficient28;
                                    (forall n. ~(4 = 0) ==> (4 * 2 divides 4 * n <=> 2 divides n))
                                    ==> (2 divides (p + 1) * (2 * p + 1) <=>
                                         (2 * (2 * p + 1) == 0) (mod 8) \/ (2 * (2 * p + 1) == 6) (mod 8)) [sufficient26] by CONV_TAC NUM_REDUCE_CONV, sufficient27;
                                    (forall n. ~(4 = 0) ==> (4 * 2 divides 4 * n <=> 2 divides n))
                                    ==> (EVEN ((p + 1) * (2 * p + 1)) <=>
                                         (2 * (2 * p + 1) == 0) (mod 8) \/ (2 * (2 * p + 1) == 6) (mod 8)) [sufficient25] by REWRITE_TAC [GSYM DIVIDES_2], sufficient26;
                                    EVEN ((p + 1) * (2 * p + 1)) <=>
                                    (2 * (2 * p + 1) == 0) (mod 8) \/ (2 * (2 * p + 1) == 6) (mod 8) [sufficient24] by MP_TAC
                                      (GEN (parse_term "n:num")
                                         (SPECL [parse_term "2"; parse_term "n:num"; parse_term "4"]
                                            DIVIDES_LMUL2_EQ)), sufficient25;
                                  qed by REWRITE_TAC
                                    [ARITH_RULE
                                       (parse_term
                                          "((2 * p + 1) * ((2 * p + 1) + 1)) DIV 2 =\n                            (p + 1) * (2 * p + 1)")], sufficient24;
                                end;
                              qed by DISCH_THEN (DISJ_CASES_THEN (X_CHOOSE_THEN (parse_term "p:num") SUBST1_TAC)), first2, second2;
                            qed by MP_TAC
                              (SPEC (parse_term "m:num")
                                 (REWRITE_RULE [EVEN_EXISTS; ODD_EXISTS; ADD1] EVEN_OR_ODD)), sufficient13;
                          qed by AP_TERM_TAC, sufficient12;
                        qed by AP_THM_TAC, sufficient11;
                      qed by AP_THM_TAC, sufficient10;
                    qed by REWRITE_TAC [INT_POW_NEG; INT_POW_ONE], sufficient9;
                  qed by REWRITE_TAC
                    [NUMBER_RULE (parse_term "(n + 1 == 7) (mod p) <=> (n == 6) (mod p)")], sufficient8;
                qed by REWRITE_TAC
                  [NUMBER_RULE (parse_term "(n + 1 == 1) (mod p) <=> (n == 0) (mod p)")], sufficient7;
              qed by DISCH_THEN SUBST1_TAC, sufficient6;
            qed by REWRITE_TAC
              [ARITH_RULE
                 (parse_term "((2 * m + 1) EXP 2 - 1) DIV 8 = (m * (m + 1)) DIV 2")], sufficient5;
          qed by SIMP_TAC [ODD_EXISTS; ADD1; LEFT_IMP_EXISTS_THM], sufficient4;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_EVEN])), hyp2, sufficient3;
      qed by REWRITE_TAC [], sufficient2;
    end;
  qed by COND_CASES_TAC, first, second;
qed by REWRITE_TAC [JACOBI_OF_2], sufficient;
|miz}));;

let JACOBI_RECIPROCITY_ALT = Miz3_inline.prove
 (`!m n. ODD m /\ ODD n
         ==> jacobi(m,n) * jacobi(n,m) =
             if coprime(m,n) then --(&1) pow ((m - 1) DIV 2 * (n - 1) DIV 2)
             else &0`,
  ("@binding:Library/jacobi.ml:559:4:JACOBI_RECIPROCITY_ALT:0", {miz|!(m:num) (n:num).
    (ODD:num->bool) (m:num) /\ (ODD:num->bool) (n:num)
    ==> (int_mul:int->int->int)
        ((jacobi:num#num->int) ((m:num),(n:num)))
        ((jacobi:num#num->int) ((n:num),(m:num))) =
        (if (num_coprime:num#num->bool) ((m:num),(n:num))
         then (int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
              (((m:num) - 1) DIV 2 * ((n:num) - 1) DIV 2)
         else (int_of_num:num->int)0) [1]
proof
  let m n be num;
  (num_coprime:num#num->bool) ((m:num),(n:num))
  ==> (ODD:num->bool) (m:num) /\ (ODD:num->bool) (n:num)
  ==> (int_mul:int->int->int) ((jacobi:num#num->int) ((m:num),(n:num)))
      ((jacobi:num#num->int) ((n:num),(m:num))) =
      (int_pow:int->num->int)
      ((int_neg:int->int) ((int_of_num:num->int)1))
      (((m:num) - 1) DIV 2 * ((n:num) - 1) DIV 2) [2]
  proof
    assume (num_coprime:num#num->bool) ((m:num),(n:num)) [3];
    !(n:num).
        (ODD:num->bool) (n:num)
        ==> (int_mul:int->int->int) ((int_of_num:num->int)1)
            ((int_of_num:num->int)1) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            0 [4] from CONV_TAC INT_REDUCE_CONV;
    !(n:num).
        (ODD:num->bool) (n:num) /\
        (num_coprime:num#num->bool) (1,(n:num))
        ==> (int_mul:int->int->int) ((jacobi:num#num->int) (1,(n:num)))
            ((jacobi:num#num->int) ((n:num),1)) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            (0 * ((n:num) - 1) DIV 2) [5]
      by MIZ3_HOL_BRANCHES [] 1 (ASM_SIMP_TAC [COPRIME_1; JACOBI_1; MULT_CLAUSES; ODD]),4;
    !(p:num).
        (prime:num->bool) (p:num)
        ==> (!(n:num).
                 (ODD:num->bool) (p:num) /\
                 (ODD:num->bool) (n:num) /\
                 (num_coprime:num#num->bool) ((p:num),(n:num))
                 ==> (int_mul:int->int->int)
                     ((jacobi:num#num->int) ((p:num),(n:num)))
                     ((jacobi:num#num->int) ((n:num),(p:num))) =
                     (int_pow:int->num->int)
                     ((int_neg:int->int) ((int_of_num:num->int)1))
                     (((p:num) - 1) DIV 2 * ((n:num) - 1) DIV 2)) [6]
    proof
      let p be num;
      (prime:num->bool) (p:num)
      ==> (!(n:num).
               (ODD:num->bool) (p:num) /\
               (ODD:num->bool) (n:num) /\
               (num_coprime:num#num->bool) ((p:num),(n:num))
               ==> (int_mul:int->int->int)
                   ((jacobi:num#num->int) ((p:num),(n:num)))
                   ((jacobi:num#num->int) ((n:num),(p:num))) =
                   (int_pow:int->num->int)
                   ((int_neg:int->int) ((int_of_num:num->int)1))
                   (((p:num) - 1) DIV 2 * ((n:num) - 1) DIV 2)) [7]
      proof
        assume (prime:num->bool) (p:num) [8];
        (ODD:num->bool) (p:num)
        ==> (int_mul:int->int->int) ((int_of_num:num->int)1)
            ((int_of_num:num->int)1) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            0 [9] by MIZ3_HOL_CONTEXT [""] (CONV_TAC INT_REDUCE_CONV),8;
        (ODD:num->bool) (p:num) /\
        (num_coprime:num#num->bool) ((p:num),1)
        ==> (int_mul:int->int->int) ((jacobi:num#num->int) ((p:num),1))
            ((jacobi:num#num->int) (1,(p:num))) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            (((p:num) - 1) DIV 2 * 0) [10]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [COPRIME_1; JACOBI_1; MULT_CLAUSES; ODD]),8,9;
        !(q:num).
            (prime:num->bool) (q:num)
            ==> (ODD:num->bool) (p:num) /\
                (ODD:num->bool) (q:num) /\
                (num_coprime:num#num->bool) ((p:num),(q:num))
            ==> (int_mul:int->int->int)
                ((jacobi:num#num->int) ((p:num),(q:num)))
                ((jacobi:num#num->int) ((q:num),(p:num))) =
                (int_pow:int->num->int)
                ((int_neg:int->int) ((int_of_num:num->int)1))
                (((p:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [11]
        proof
          let q be num;
          (prime:num->bool) (q:num)
          ==> (ODD:num->bool) (p:num) /\
              (ODD:num->bool) (q:num) /\
              (num_coprime:num#num->bool) ((p:num),(q:num))
          ==> (int_mul:int->int->int)
              ((jacobi:num#num->int) ((p:num),(q:num)))
              ((jacobi:num#num->int) ((q:num),(p:num))) =
              (int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
              (((p:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [12]
          proof
            assume (prime:num->bool) (q:num) [13];
            (num_coprime:num#num->bool) ((p:num),(q:num))
            ==> (ODD:num->bool) (q:num)
            ==> (ODD:num->bool) (p:num)
            ==> (int_mul:int->int->int)
                ((jacobi:num#num->int) ((p:num),(q:num)))
                ((jacobi:num#num->int) ((q:num),(p:num))) =
                (int_pow:int->num->int)
                ((int_neg:int->int) ((int_of_num:num->int)1))
                (((p:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [14]
            proof
              assume (num_coprime:num#num->bool) ((p:num),(q:num)) [15];
              assume (ODD:num->bool) (q:num) [16];
              assume (ODD:num->bool) (p:num) [17];
              !(r:num).
                  (p:num) = 2 * (r:num) + 1
                  ==> (!(m:num).
                           (q:num) = 2 * (m:num) + 1
                           ==> (int_mul:int->int->int)
                               ((jacobi:num#num->int)
                               ((p:num),(q:num)))
                               ((jacobi:num#num->int)
                               ((q:num),(p:num))) =
                               (int_pow:int->num->int)
                               ((int_neg:int->int)
                               ((int_of_num:num->int)1))
                               (((p:num) - 1) DIV 2 *
                                ((q:num) - 1) DIV 2)) [18]
              proof
                let r be num;
                2 * (r:num) + 1 = (p:num)
                ==> (!(m:num).
                         (q:num) = 2 * (m:num) + 1
                         ==> (int_mul:int->int->int)
                             ((jacobi:num#num->int) ((p:num),(q:num)))
                             ((jacobi:num#num->int) ((q:num),(p:num))) =
                             (int_pow:int->num->int)
                             ((int_neg:int->int)
                             ((int_of_num:num->int)1))
                             (((p:num) - 1) DIV 2 *
                              ((q:num) - 1) DIV 2)) [19]
                proof
                  assume 2 * (r:num) + 1 = (p:num) [20];
                  !(s:num).
                      (q:num) = 2 * (s:num) + 1
                      ==> (int_mul:int->int->int)
                          ((jacobi:num#num->int) ((p:num),(q:num)))
                          ((jacobi:num#num->int) ((q:num),(p:num))) =
                          (int_pow:int->num->int)
                          ((int_neg:int->int) ((int_of_num:num->int)1))
                          (((p:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [21]
                  proof
                    let s be num;
                    2 * (s:num) + 1 = (q:num)
                    ==> (int_mul:int->int->int)
                        ((jacobi:num#num->int) ((p:num),(q:num)))
                        ((jacobi:num#num->int) ((q:num),(p:num))) =
                        (int_pow:int->num->int)
                        ((int_neg:int->int) ((int_of_num:num->int)1))
                        (((p:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [22]
                    proof
                      assume 2 * (s:num) + 1 = (q:num) [23];
                      ((2 * (r:num) + 1) - 1) DIV 2 = (r:num) /\
                      ((2 * (s:num) + 1) - 1) DIV 2 = (s:num) [24]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),8,13,15,20,23;
                      ((p:num) - 1) DIV 2 = (r:num) /\
                      ((q:num) - 1) DIV 2 = (s:num) [25]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["p"; "q"]),8,13,15,20,23,24;
                      !(x:num) (y:num).
                          ((x:num) IN 1..(r:num) /\
                           (y:num) IN 1..(s:num) /\
                           (p:num) * (y:num) < (q:num) * (x:num) /\
                           (q:num) * (x:num) <=
                           (p:num) * (y:num) + (s:num) \/
                           (x:num) IN 1..(r:num) /\
                           (y:num) IN 1..(s:num) /\
                           (q:num) * (x:num) + (r:num) <
                           (p:num) * (y:num) \/
                           (x:num) IN 1..(r:num) /\
                           (y:num) IN 1..(s:num) /\
                           (p:num) * (y:num) + (s:num) <
                           (q:num) * (x:num) \/
                           (x:num) IN 1..(r:num) /\
                           (y:num) IN 1..(s:num) /\
                           (q:num) * (x:num) < (p:num) * (y:num) /\
                           (p:num) * (y:num) <=
                           (q:num) * (x:num) + (r:num)) =
                          ((x:num) IN 1..(r:num) /\
                           (y:num) IN 1..(s:num)) [26]
                      proof
                        let x y be num;
                        (y:num) IN 1..(s:num)
                        ==> (x:num) IN 1..(r:num)
                        ==> ((x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (p:num) * (y:num) < (q:num) * (x:num) /\
                             (q:num) * (x:num) <=
                             (p:num) * (y:num) + (s:num) \/
                             (x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (q:num) * (x:num) + (r:num) <
                             (p:num) * (y:num) \/
                             (x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (p:num) * (y:num) + (s:num) <
                             (q:num) * (x:num) \/
                             (x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (q:num) * (x:num) < (p:num) * (y:num) /\
                             (p:num) * (y:num) <=
                             (q:num) * (x:num) + (r:num)) =
                            ((x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num)) [27]
                        proof
                          assume (y:num) IN 1..(s:num) [28];
                          assume (x:num) IN 1..(r:num) [29];
                          (num_divides:num->num->bool) (p:num) (q:num)
                          ==> (F:bool) [30]
                          proof
                            assume (num_divides:num->num->bool) (p:num)
                                   (q:num) [31];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_REFL; PRIME_1; coprime]),8,13,15,20,23,29,28,31;
                          (num_divides:num->num->bool) (p:num) (x:num)
                          ==> (F:bool) [32]
                          proof
                            assume (num_divides:num->num->bool) (p:num)
                                   (x:num) [33];
                            1 <= (x:num) /\ (x:num) <= (r:num)
                            ==> ~(2 * (r:num) + 1 <= (x:num) \/
                                  (x:num) = 0) [34]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ARITH_TAC),8,13,15,20,23,28;
                            1 <= (x:num) /\ (x:num) <= (r:num)
                            ==> ~((p:num) <= (x:num) \/ (x:num) = 0) [35]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "p"),8,13,15,20,23,28,34;
                            (x:num) IN 1..(r:num)
                            ==> (p:num) <= (x:num) \/ (x:num) = 0
                            ==> (F:bool) [36]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_NUMSEG]),8,13,15,20,23,28,35;
                            (p:num) <= (x:num) \/ (x:num) = 0
                            ==> (F:bool) [37]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "x IN 1..r")),8,13,15,20,23,29,28,36;
                            (F:bool) [38]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE))),8,13,15,20,23,29,28,33,37;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),8,13,15,20,23,29,28,33,38;
                          ~((num_divides:num->num->bool) (p:num)
                            (q:num) \/
                            (num_divides:num->num->bool) (p:num)
                            (x:num)) [39]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),8,13,15,20,23,29,28,30,32;
                          (num_divides:num->num->bool) (p:num)
                          ((q:num) * (x:num)) =
                          (num_divides:num->num->bool) (p:num)
                          ((p:num) * (y:num))
                          ==> (F:bool) [40]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PRIME_DIVPROD_EQ; DIVIDES_REFL]),8,13,15,20,23,29,28,39;
                          ~((q:num) * (x:num) = (p:num) * (y:num)) [41]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "(divides) (p:num)")))),8,13,15,20,23,29,28,40;
                          (p:num) * (y:num) < (q:num) * (x:num) /\
                          (q:num) * (x:num) <=
                          (p:num) * (y:num) + (s:num) \/
                          (q:num) * (x:num) + (r:num) <
                          (p:num) * (y:num) \/
                          (p:num) * (y:num) + (s:num) <
                          (q:num) * (x:num) \/
                          (q:num) * (x:num) < (p:num) * (y:num) /\
                          (p:num) * (y:num) <=
                          (q:num) * (x:num) + (r:num) [42] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "~(q * x:num = p * y)")
  (fun th -> then_ (MP_TAC th) ARITH_TAC)),8,13,15,20,23,29,28,41;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),8,13,15,20,23,29,28,42;
                        ~((y:num) IN 1..(s:num))
                        ==> (x:num) IN 1..(r:num)
                        ==> ((x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (p:num) * (y:num) < (q:num) * (x:num) /\
                             (q:num) * (x:num) <=
                             (p:num) * (y:num) + (s:num) \/
                             (x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (q:num) * (x:num) + (r:num) <
                             (p:num) * (y:num) \/
                             (x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (p:num) * (y:num) + (s:num) <
                             (q:num) * (x:num) \/
                             (x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (q:num) * (x:num) < (p:num) * (y:num) /\
                             (p:num) * (y:num) <=
                             (q:num) * (x:num) + (r:num)) =
                            ((x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num)) [43]
                        proof
                          assume ~((y:num) IN 1..(s:num)) [44];
                          assume (x:num) IN 1..(r:num) [45];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),8,13,15,20,23,45,44;
                        (y:num) IN 1..(s:num)
                        ==> ~((x:num) IN 1..(r:num))
                        ==> ((x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (p:num) * (y:num) < (q:num) * (x:num) /\
                             (q:num) * (x:num) <=
                             (p:num) * (y:num) + (s:num) \/
                             (x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (q:num) * (x:num) + (r:num) <
                             (p:num) * (y:num) \/
                             (x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (p:num) * (y:num) + (s:num) <
                             (q:num) * (x:num) \/
                             (x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (q:num) * (x:num) < (p:num) * (y:num) /\
                             (p:num) * (y:num) <=
                             (q:num) * (x:num) + (r:num)) =
                            ((x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num)) [46]
                        proof
                          assume (y:num) IN 1..(s:num) [47];
                          assume ~((x:num) IN 1..(r:num)) [48];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),8,13,15,20,23,48,47;
                        ~((y:num) IN 1..(s:num))
                        ==> ~((x:num) IN 1..(r:num))
                        ==> ((x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (p:num) * (y:num) < (q:num) * (x:num) /\
                             (q:num) * (x:num) <=
                             (p:num) * (y:num) + (s:num) \/
                             (x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (q:num) * (x:num) + (r:num) <
                             (p:num) * (y:num) \/
                             (x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (p:num) * (y:num) + (s:num) <
                             (q:num) * (x:num) \/
                             (x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (q:num) * (x:num) < (p:num) * (y:num) /\
                             (p:num) * (y:num) <=
                             (q:num) * (x:num) + (r:num)) =
                            ((x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num)) [49]
                        proof
                          assume ~((y:num) IN 1..(s:num)) [50];
                          assume ~((x:num) IN 1..(r:num)) [51];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),8,13,15,20,23,51,50;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "x IN 1..r"; parse_term "y IN 1..s"]),8,13,15,20,23,27,43,46,49;
                      !(p1:num) (p2:num).
                          ((p1:num) IN 1..(r:num) /\
                           (p2:num) IN 1..(s:num) /\
                           (p:num) * (p2:num) < (q:num) * (p1:num) /\
                           (q:num) * (p1:num) <=
                           (p:num) * (p2:num) + (s:num) \/
                           (p1:num) IN 1..(r:num) /\
                           (p2:num) IN 1..(s:num) /\
                           (q:num) * (p1:num) + (r:num) <
                           (p:num) * (p2:num) \/
                           (p1:num) IN 1..(r:num) /\
                           (p2:num) IN 1..(s:num) /\
                           (p:num) * (p2:num) + (s:num) <
                           (q:num) * (p1:num) \/
                           (p1:num) IN 1..(r:num) /\
                           (p2:num) IN 1..(s:num) /\
                           (q:num) * (p1:num) < (p:num) * (p2:num) /\
                           (p:num) * (p2:num) <=
                           (q:num) * (p1:num) + (r:num)) =
                          ((p1:num) IN 1..(r:num) /\
                           (p2:num) IN 1..(s:num)) [52]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "y:num"]),8,13,15,20,23,26;
                      {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                         (y:num) IN 1..(s:num) /\
                                         (p:num) * (y:num) <
                                         (q:num) * (x:num) /\
                                         (q:num) * (x:num) <=
                                         (p:num) * (y:num) + (s:num)} UNION
                      {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                         (y:num) IN 1..(s:num) /\
                                         (q:num) * (x:num) + (r:num) <
                                         (p:num) * (y:num)} UNION
                      {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                         (y:num) IN 1..(s:num) /\
                                         (p:num) * (y:num) + (s:num) <
                                         (q:num) * (x:num)} UNION
                      {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                         (y:num) IN 1..(s:num) /\
                                         (q:num) * (x:num) <
                                         (p:num) * (y:num) /\
                                         (p:num) * (y:num) <=
                                         (q:num) * (x:num) + (r:num)} =
                      (1..(r:num)) CROSS (1..(s:num)) [53] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [PAIRWISE;
  DISJOINT;
  EXTENSION;
  NOT_IN_EMPTY;
  FORALL_PAIR_THM;
  ALL;
  IN_UNION;
  IN_CROSS;
  IN_ELIM_PAIR_THM;
  IN_INTER]),8,13,15,20,23,52;
                      ((!(p1:num) (p2:num).
                            ~(((p1:num) IN 1..(r:num) /\
                               (p2:num) IN 1..(s:num) /\
                               (p:num) * (p2:num) < (q:num) * (p1:num) /\
                               (q:num) * (p1:num) <=
                               (p:num) * (p2:num) + (s:num)) /\
                              (p1:num) IN 1..(r:num) /\
                              (p2:num) IN 1..(s:num) /\
                              (q:num) * (p1:num) + (r:num) <
                              (p:num) * (p2:num))) /\
                       (!(p1:num) (p2:num).
                            ~(((p1:num) IN 1..(r:num) /\
                               (p2:num) IN 1..(s:num) /\
                               (p:num) * (p2:num) < (q:num) * (p1:num) /\
                               (q:num) * (p1:num) <=
                               (p:num) * (p2:num) + (s:num)) /\
                              (p1:num) IN 1..(r:num) /\
                              (p2:num) IN 1..(s:num) /\
                              (p:num) * (p2:num) + (s:num) <
                              (q:num) * (p1:num))) /\
                       (!(p1:num) (p2:num).
                            ~(((p1:num) IN 1..(r:num) /\
                               (p2:num) IN 1..(s:num) /\
                               (p:num) * (p2:num) < (q:num) * (p1:num) /\
                               (q:num) * (p1:num) <=
                               (p:num) * (p2:num) + (s:num)) /\
                              (p1:num) IN 1..(r:num) /\
                              (p2:num) IN 1..(s:num) /\
                              (q:num) * (p1:num) < (p:num) * (p2:num) /\
                              (p:num) * (p2:num) <=
                              (q:num) * (p1:num) + (r:num)))) /\
                      ((!(p1:num) (p2:num).
                            ~(((p1:num) IN 1..(r:num) /\
                               (p2:num) IN 1..(s:num) /\
                               (q:num) * (p1:num) + (r:num) <
                               (p:num) * (p2:num)) /\
                              (p1:num) IN 1..(r:num) /\
                              (p2:num) IN 1..(s:num) /\
                              (p:num) * (p2:num) + (s:num) <
                              (q:num) * (p1:num))) /\
                       (!(p1:num) (p2:num).
                            ~(((p1:num) IN 1..(r:num) /\
                               (p2:num) IN 1..(s:num) /\
                               (q:num) * (p1:num) + (r:num) <
                               (p:num) * (p2:num)) /\
                              (p1:num) IN 1..(r:num) /\
                              (p2:num) IN 1..(s:num) /\
                              (q:num) * (p1:num) < (p:num) * (p2:num) /\
                              (p:num) * (p2:num) <=
                              (q:num) * (p1:num) + (r:num)))) /\
                      (!(p1:num) (p2:num).
                           ~(((p1:num) IN 1..(r:num) /\
                              (p2:num) IN 1..(s:num) /\
                              (p:num) * (p2:num) + (s:num) <
                              (q:num) * (p1:num)) /\
                             (p1:num) IN 1..(r:num) /\
                             (p2:num) IN 1..(s:num) /\
                             (q:num) * (p1:num) < (p:num) * (p2:num) /\
                             (p:num) * (p2:num) <=
                             (q:num) * (p1:num) + (r:num))) [54]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),8,13,15,20,23;
                      (PAIRWISE:((num#num->bool)->(num#num->bool)->bool)->(num#num->bool)list->bool)
                      (DISJOINT:(num#num->bool)->(num#num->bool)->bool)
                      [{(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                          (y:num) IN 1..(s:num) /\
                                          (p:num) * (y:num) <
                                          (q:num) * (x:num) /\
                                          (q:num) * (x:num) <=
                                          (p:num) * (y:num) + (s:num)};
                       {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                          (y:num) IN 1..(s:num) /\
                                          (q:num) * (x:num) + (r:num) <
                                          (p:num) * (y:num)};
                       {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                          (y:num) IN 1..(s:num) /\
                                          (p:num) * (y:num) + (s:num) <
                                          (q:num) * (x:num)};
                       {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                          (y:num) IN 1..(s:num) /\
                                          (q:num) * (x:num) <
                                          (p:num) * (y:num) /\
                                          (p:num) * (y:num) <=
                                          (q:num) * (x:num) + (r:num)}] [55] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [PAIRWISE;
  DISJOINT;
  EXTENSION;
  NOT_IN_EMPTY;
  FORALL_PAIR_THM;
  ALL;
  IN_UNION;
  IN_CROSS;
  IN_ELIM_PAIR_THM;
  IN_INTER]),8,13,15,20,23,54;
                      !(x:num) (y:num).
                          (1 <= (x:num) /\ (x:num) <= (r:num)) /\
                          (1 <= (y:num) /\ (y:num) <= (s:num)) /\
                          (q:num) * (x:num) + (r:num) <
                          (p:num) * (y:num)
                          ==> ((1 <= ((r:num) + 1) - (x:num) /\
                                ((r:num) + 1) - (x:num) <= (r:num)) /\
                               (1 <= ((s:num) + 1) - (y:num) /\
                                ((s:num) + 1) - (y:num) <= (s:num)) /\
                               (p:num) * (((s:num) + 1) - (y:num)) +
                               (s:num) <
                               (q:num) * (((r:num) + 1) - (x:num))) /\
                              ((r:num) + 1) - (((r:num) + 1) - (x:num)) =
                              (x:num) /\
                              ((s:num) + 1) - (((s:num) + 1) - (y:num)) =
                              (y:num) [56]
                      proof
                        let x y be num;
                        (q:num) * (x:num) + (r:num) < (p:num) * (y:num)
                        ==> (y:num) <= (s:num)
                        ==> 1 <= (y:num)
                        ==> (x:num) <= (r:num)
                        ==> 1 <= (x:num)
                        ==> (p:num) * ((s:num) + 1) - (p:num) * (y:num) +
                            (s:num) <
                            (q:num) * ((r:num) + 1) - (q:num) * (x:num) [57]
                        proof
                          assume (q:num) * (x:num) + (r:num) <
                                 (p:num) * (y:num) [58];
                          assume (y:num) <= (s:num) [59];
                          assume 1 <= (y:num) [60];
                          assume (x:num) <= (r:num) [61];
                          assume 1 <= (x:num) [62];
                          (2 * (s:num) + 1) * (x:num) + (r:num) <
                          (2 * (r:num) + 1) * (y:num)
                          ==> (y:num) <= (s:num)
                          ==> 1 <= (y:num)
                          ==> (x:num) <= (r:num)
                          ==> 1 <= (x:num)
                          ==> (num_coprime:num#num->bool)
                              (2 * (r:num) + 1,2 * (s:num) + 1)
                          ==> (prime:num->bool) (2 * (s:num) + 1)
                          ==> (prime:num->bool) (2 * (r:num) + 1)
                          ==> (2 * (s:num) + 1) * (x:num) +
                              (2 * (r:num) + 1) * ((s:num) + 1) +
                              (s:num) <
                              (2 * (r:num) + 1) * (y:num) +
                              (2 * (s:num) + 1) * ((r:num) + 1) [63]
                          proof
                            assume (2 * (s:num) + 1) * (x:num) +
                                   (r:num) <
                                   (2 * (r:num) + 1) * (y:num) [64];
                            assume (y:num) <= (s:num) [65];
                            assume 1 <= (y:num) [66];
                            assume (x:num) <= (r:num) [67];
                            assume 1 <= (x:num) [68];
                            assume (num_coprime:num#num->bool)
                                   (2 * (r:num) + 1,2 * (s:num) + 1) [69];
                            assume (prime:num->bool) (2 * (s:num) + 1) [70];
                            assume (prime:num->bool) (2 * (r:num) + 1) [71];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),71,70,69,68,67,66,65,64;
                          (q:num) * (x:num) +
                          (p:num) * ((s:num) + 1) +
                          (s:num) <
                          (p:num) * (y:num) + (q:num) * ((r:num) + 1) [72]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM))),8,13,15,20,23,62,61,60,59,58,63;
                          (p:num) * (y:num) <= (p:num) * ((s:num) + 1) /\
                          (q:num) * (x:num) +
                          (p:num) * ((s:num) + 1) +
                          (s:num) <
                          (p:num) * (y:num) + (q:num) * ((r:num) + 1) [73]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [LE_MULT_LCANCEL; ARITH_RULE (parse_term "x <= r ==> x <= r + 1")]),8,13,15,20,23,62,61,60,59,58,72;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term "x:num <= y /\\ v + y + z < x + u ==> (y - x) + z < u - v"))),8,13,15,20,23,62,61,60,59,58,73;
                        (1 <= (x:num) /\ (x:num) <= (r:num)) /\
                        (1 <= (y:num) /\ (y:num) <= (s:num)) /\
                        (q:num) * (x:num) + (r:num) < (p:num) * (y:num)
                        ==> (p:num) * ((s:num) + 1) - (p:num) * (y:num) +
                            (s:num) <
                            (q:num) * ((r:num) + 1) - (q:num) * (x:num) [74]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),8,13,15,20,23,57;
                        (1 <= (x:num) /\ (x:num) <= (r:num)) /\
                        (1 <= (y:num) /\ (y:num) <= (s:num)) /\
                        (q:num) * (x:num) + (r:num) < (p:num) * (y:num)
                        ==> (p:num) * (((s:num) + 1) - (y:num)) +
                            (s:num) <
                            (q:num) * (((r:num) + 1) - (x:num)) [75]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_SUB_DISTRIB]),8,13,15,20,23,74;
                        (1 <= (x:num) /\ (x:num) <= (r:num)) /\
                        (1 <= (y:num) /\ (y:num) <= (s:num)) /\
                        (q:num) * (x:num) + (r:num) < (p:num) * (y:num)
                        ==> (1 <= ((r:num) + 1) - (x:num) /\
                             ((r:num) + 1) - (x:num) <= (r:num)) /\
                            (1 <= ((s:num) + 1) - (y:num) /\
                             ((s:num) + 1) - (y:num) <= (s:num)) /\
                            (p:num) * (((s:num) + 1) - (y:num)) +
                            (s:num) <
                            (q:num) * (((r:num) + 1) - (x:num)) [76]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC
  [ARITH_RULE
     (parse_term
        "1 <= x /\\ x <= y ==> 1 <= (y + 1) - x /\\ (y + 1) - x <= y")]),8,13,15,20,23,75;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [ARITH_RULE (parse_term "x <= y ==> (y + 1) - ((y + 1) - x) = x")]),8,13,15,20,23,76;
                      !(p1:num) (p2:num).
                          (1 <= (p1:num) /\ (p1:num) <= (r:num)) /\
                          (1 <= (p2:num) /\ (p2:num) <= (s:num)) /\
                          (q:num) * (p1:num) + (r:num) <
                          (p:num) * (p2:num)
                          ==> ((1 <= ((r:num) + 1) - (p1:num) /\
                                ((r:num) + 1) - (p1:num) <= (r:num)) /\
                               (1 <= ((s:num) + 1) - (p2:num) /\
                                ((s:num) + 1) - (p2:num) <= (s:num)) /\
                               (p:num) * (((s:num) + 1) - (p2:num)) +
                               (s:num) <
                               (q:num) * (((r:num) + 1) - (p1:num))) /\
                              ((r:num) + 1) -
                              (((r:num) + 1) - (p1:num)) =
                              (p1:num) /\
                              ((s:num) + 1) -
                              (((s:num) + 1) - (p2:num)) =
                              (p2:num) [77]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "y:num"]),8,13,15,20,23,56;
                      !(x:num) (y:num).
                          (1 <= (x:num) /\ (x:num) <= (r:num)) /\
                          (1 <= (y:num) /\ (y:num) <= (s:num)) /\
                          (p:num) * (y:num) + (s:num) <
                          (q:num) * (x:num)
                          ==> ((1 <= ((r:num) + 1) - (x:num) /\
                                ((r:num) + 1) - (x:num) <= (r:num)) /\
                               (1 <= ((s:num) + 1) - (y:num) /\
                                ((s:num) + 1) - (y:num) <= (s:num)) /\
                               (q:num) * (((r:num) + 1) - (x:num)) +
                               (r:num) <
                               (p:num) * (((s:num) + 1) - (y:num))) /\
                              ((r:num) + 1) - (((r:num) + 1) - (x:num)) =
                              (x:num) /\
                              ((s:num) + 1) - (((s:num) + 1) - (y:num)) =
                              (y:num) [78]
                      proof
                        let x y be num;
                        (p:num) * (y:num) + (s:num) < (q:num) * (x:num)
                        ==> (y:num) <= (s:num)
                        ==> 1 <= (y:num)
                        ==> (x:num) <= (r:num)
                        ==> 1 <= (x:num)
                        ==> (q:num) * ((r:num) + 1) - (q:num) * (x:num) +
                            (r:num) <
                            (p:num) * ((s:num) + 1) - (p:num) * (y:num) [79]
                        proof
                          assume (p:num) * (y:num) + (s:num) <
                                 (q:num) * (x:num) [80];
                          assume (y:num) <= (s:num) [81];
                          assume 1 <= (y:num) [82];
                          assume (x:num) <= (r:num) [83];
                          assume 1 <= (x:num) [84];
                          (2 * (r:num) + 1) * (y:num) + (s:num) <
                          (2 * (s:num) + 1) * (x:num)
                          ==> (y:num) <= (s:num)
                          ==> 1 <= (y:num)
                          ==> (x:num) <= (r:num)
                          ==> 1 <= (x:num)
                          ==> (num_coprime:num#num->bool)
                              (2 * (r:num) + 1,2 * (s:num) + 1)
                          ==> (prime:num->bool) (2 * (s:num) + 1)
                          ==> (prime:num->bool) (2 * (r:num) + 1)
                          ==> (2 * (r:num) + 1) * (y:num) +
                              (2 * (s:num) + 1) * ((r:num) + 1) +
                              (r:num) <
                              (2 * (s:num) + 1) * (x:num) +
                              (2 * (r:num) + 1) * ((s:num) + 1) [85]
                          proof
                            assume (2 * (r:num) + 1) * (y:num) +
                                   (s:num) <
                                   (2 * (s:num) + 1) * (x:num) [86];
                            assume (y:num) <= (s:num) [87];
                            assume 1 <= (y:num) [88];
                            assume (x:num) <= (r:num) [89];
                            assume 1 <= (x:num) [90];
                            assume (num_coprime:num#num->bool)
                                   (2 * (r:num) + 1,2 * (s:num) + 1) [91];
                            assume (prime:num->bool) (2 * (s:num) + 1) [92];
                            assume (prime:num->bool) (2 * (r:num) + 1) [93];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),93,92,91,90,89,88,87,86;
                          (p:num) * (y:num) +
                          (q:num) * ((r:num) + 1) +
                          (r:num) <
                          (q:num) * (x:num) + (p:num) * ((s:num) + 1) [94]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM))),8,13,15,20,23,84,83,82,81,80,85;
                          (q:num) * (x:num) <= (q:num) * ((r:num) + 1) /\
                          (p:num) * (y:num) +
                          (q:num) * ((r:num) + 1) +
                          (r:num) <
                          (q:num) * (x:num) + (p:num) * ((s:num) + 1) [95]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [LE_MULT_LCANCEL; ARITH_RULE (parse_term "x <= r ==> x <= r + 1")]),8,13,15,20,23,84,83,82,81,80,94;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term "x:num <= y /\\ v + y + z < x + u ==> (y - x) + z < u - v"))),8,13,15,20,23,84,83,82,81,80,95;
                        (1 <= (x:num) /\ (x:num) <= (r:num)) /\
                        (1 <= (y:num) /\ (y:num) <= (s:num)) /\
                        (p:num) * (y:num) + (s:num) < (q:num) * (x:num)
                        ==> (q:num) * ((r:num) + 1) - (q:num) * (x:num) +
                            (r:num) <
                            (p:num) * ((s:num) + 1) - (p:num) * (y:num) [96]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),8,13,15,20,23,79;
                        (1 <= (x:num) /\ (x:num) <= (r:num)) /\
                        (1 <= (y:num) /\ (y:num) <= (s:num)) /\
                        (p:num) * (y:num) + (s:num) < (q:num) * (x:num)
                        ==> (q:num) * (((r:num) + 1) - (x:num)) +
                            (r:num) <
                            (p:num) * (((s:num) + 1) - (y:num)) [97]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_SUB_DISTRIB]),8,13,15,20,23,96;
                        (1 <= (x:num) /\ (x:num) <= (r:num)) /\
                        (1 <= (y:num) /\ (y:num) <= (s:num)) /\
                        (p:num) * (y:num) + (s:num) < (q:num) * (x:num)
                        ==> (1 <= ((r:num) + 1) - (x:num) /\
                             ((r:num) + 1) - (x:num) <= (r:num)) /\
                            (1 <= ((s:num) + 1) - (y:num) /\
                             ((s:num) + 1) - (y:num) <= (s:num)) /\
                            (q:num) * (((r:num) + 1) - (x:num)) +
                            (r:num) <
                            (p:num) * (((s:num) + 1) - (y:num)) [98]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC
  [ARITH_RULE
     (parse_term
        "1 <= x /\\ x <= y ==> 1 <= (y + 1) - x /\\ (y + 1) - x <= y")]),8,13,15,20,23,97;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [ARITH_RULE (parse_term "x <= y ==> (y + 1) - ((y + 1) - x) = x")]),8,13,15,20,23,98;
                      !(p1:num) (p2:num).
                          (1 <= (p1:num) /\ (p1:num) <= (r:num)) /\
                          (1 <= (p2:num) /\ (p2:num) <= (s:num)) /\
                          (p:num) * (p2:num) + (s:num) <
                          (q:num) * (p1:num)
                          ==> ((1 <= ((r:num) + 1) - (p1:num) /\
                                ((r:num) + 1) - (p1:num) <= (r:num)) /\
                               (1 <= ((s:num) + 1) - (p2:num) /\
                                ((s:num) + 1) - (p2:num) <= (s:num)) /\
                               (q:num) * (((r:num) + 1) - (p1:num)) +
                               (r:num) <
                               (p:num) * (((s:num) + 1) - (p2:num))) /\
                              ((r:num) + 1) -
                              (((r:num) + 1) - (p1:num)) =
                              (p1:num) /\
                              ((s:num) + 1) -
                              (((s:num) + 1) - (p2:num)) =
                              (p2:num) [99]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "y:num"]),8,13,15,20,23,78;
                      (!(p1:num) (p2:num).
                           (1 <= (p1:num) /\ (p1:num) <= (r:num)) /\
                           (1 <= (p2:num) /\ (p2:num) <= (s:num)) /\
                           (q:num) * (p1:num) + (r:num) <
                           (p:num) * (p2:num)
                           ==> ((1 <= ((r:num) + 1) - (p1:num) /\
                                 ((r:num) + 1) - (p1:num) <= (r:num)) /\
                                (1 <= ((s:num) + 1) - (p2:num) /\
                                 ((s:num) + 1) - (p2:num) <= (s:num)) /\
                                (p:num) * (((s:num) + 1) - (p2:num)) +
                                (s:num) <
                                (q:num) * (((r:num) + 1) - (p1:num))) /\
                               ((r:num) + 1) -
                               (((r:num) + 1) - (p1:num)) =
                               (p1:num) /\
                               ((s:num) + 1) -
                               (((s:num) + 1) - (p2:num)) =
                               (p2:num)) /\
                      (!(p1:num) (p2:num).
                           (1 <= (p1:num) /\ (p1:num) <= (r:num)) /\
                           (1 <= (p2:num) /\ (p2:num) <= (s:num)) /\
                           (p:num) * (p2:num) + (s:num) <
                           (q:num) * (p1:num)
                           ==> ((1 <= ((r:num) + 1) - (p1:num) /\
                                 ((r:num) + 1) - (p1:num) <= (r:num)) /\
                                (1 <= ((s:num) + 1) - (p2:num) /\
                                 ((s:num) + 1) - (p2:num) <= (s:num)) /\
                                (q:num) * (((r:num) + 1) - (p1:num)) +
                                (r:num) <
                                (p:num) * (((s:num) + 1) - (p2:num))) /\
                               ((r:num) + 1) -
                               (((r:num) + 1) - (p1:num)) =
                               (p1:num) /\
                               ((s:num) + 1) -
                               (((s:num) + 1) - (p2:num)) =
                               (p2:num)) [100]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),8,13,15,20,23,77,99;
                      ((((/\) :bool->bool->bool)
                        (((!) :(num#num->bool)->bool)
                         (\(x :num#num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num#num->(num#num->bool)->bool)
                              (x :num#num))
                             ((GSPEC :(num#num->bool)->num#num->bool)
                              (\(v :num#num).
                               (((?) :(num->bool)->bool)
                                (\(x :num).
                                 (((?) :(num->bool)->bool)
                                  (\(y :num).
                                   ((((SETSPEC :num#num->bool->num#num->bool)
                                      (v :num#num))
                                     ((((/\) :bool->bool->bool)
                                       ((((IN) :num->(num->bool)->bool)
                                         (x :num))
                                        ((((..) :num->num->num->bool)
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num))))
                                         (r :num))))
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :num->(num->bool)->bool)
                                          (y :num))
                                         ((((..) :num->num->num->bool)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))) (s :num))))
                                       ((((<) :num->num->bool)
                                         ((((+) :num->num->num)
                                           ((((*) :num->num->num)
                                             (q :num)) (x :num)))
                                          (r :num)))
                                        ((((*) :num->num->num)
                                          (p :num)) (y :num))))))
                                    ((((,) :num->num->num#num)
                                      (x :num)) (y :num)))))))))))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num#num->(num#num->bool)->bool)
                               (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                                 (\(f :num#num->num#num).
                                  (((!) :(num->bool)->bool)
                                   (\(x :num).
                                    (((!) :(num->bool)->bool)
                                     (\(y :num).
                                      (((GEQ :num#num->num#num->bool)
                                        ((f :num#num->num#num)
                                         ((((,) :num->num->num#num)
                                           (x :num)) (y :num))))
                                       ((((,) :num->num->num#num)
                                         ((((-) :num->num->num)
                                           ((((+) :num->num->num)
                                             (r :num))
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num))))) (x :num)))
                                        ((((-) :num->num->num)
                                          ((((+) :num->num->num)
                                            (s :num))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num))))) (y :num))))))))))
                                (x :num#num)))
                              ((GSPEC :(num#num->bool)->num#num->bool)
                               (\(v :num#num).
                                (((?) :(num->bool)->bool)
                                 (\(x :num).
                                  (((?) :(num->bool)->bool)
                                   (\(y :num).
                                    ((((SETSPEC :num#num->bool->num#num->bool)
                                       (v :num#num))
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :num->(num->bool)->bool)
                                          (x :num))
                                         ((((..) :num->num->num->bool)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))) (r :num))))
                                       ((((/\) :bool->bool->bool)
                                         ((((IN) :num->(num->bool)->bool)
                                           (y :num))
                                          ((((..) :num->num->num->bool)
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))) (s :num))))
                                        ((((<) :num->num->bool)
                                          ((((+) :num->num->num)
                                            ((((*) :num->num->num)
                                              (p :num)) (y :num)))
                                           (s :num)))
                                         ((((*) :num->num->num)
                                           (q :num)) (x :num))))))
                                     ((((,) :num->num->num#num)
                                       (x :num)) (y :num)))))))))))
                            ((((=) :num#num->num#num->bool)
                              (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                                (\(f :num#num->num#num).
                                 (((!) :(num->bool)->bool)
                                  (\(x :num).
                                   (((!) :(num->bool)->bool)
                                    (\(y :num).
                                     (((GEQ :num#num->num#num->bool)
                                       ((f :num#num->num#num)
                                        ((((,) :num->num->num#num)
                                          (x :num)) (y :num))))
                                      ((((,) :num->num->num#num)
                                        ((((-) :num->num->num)
                                          ((((+) :num->num->num)
                                            (r :num))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num))))) (x :num)))
                                       ((((-) :num->num->num)
                                         ((((+) :num->num->num)
                                           (s :num))
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num)))))
                                        (y :num))))))))))
                               (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                                 (\(f :num#num->num#num).
                                  (((!) :(num->bool)->bool)
                                   (\(x :num).
                                    (((!) :(num->bool)->bool)
                                     (\(y :num).
                                      (((GEQ :num#num->num#num->bool)
                                        ((f :num#num->num#num)
                                         ((((,) :num->num->num#num)
                                           (x :num)) (y :num))))
                                       ((((,) :num->num->num#num)
                                         ((((-) :num->num->num)
                                           ((((+) :num->num->num)
                                             (r :num))
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num))))) (x :num)))
                                        ((((-) :num->num->num)
                                          ((((+) :num->num->num)
                                            (s :num))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num))))) (y :num))))))))))
                                (x :num#num)))) (x :num#num)))))))
                       (((!) :(num#num->bool)->bool)
                        (\(y :num#num).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :num#num->(num#num->bool)->bool)
                             (y :num#num))
                            ((GSPEC :(num#num->bool)->num#num->bool)
                             (\(v :num#num).
                              (((?) :(num->bool)->bool)
                               (\(x :num).
                                (((?) :(num->bool)->bool)
                                 (\(y :num).
                                  ((((SETSPEC :num#num->bool->num#num->bool)
                                     (v :num#num))
                                    ((((/\) :bool->bool->bool)
                                      ((((IN) :num->(num->bool)->bool)
                                        (x :num))
                                       ((((..) :num->num->num->bool)
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num))))
                                        (r :num))))
                                     ((((/\) :bool->bool->bool)
                                       ((((IN) :num->(num->bool)->bool)
                                         (y :num))
                                        ((((..) :num->num->num->bool)
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num))))
                                         (s :num))))
                                      ((((<) :num->num->bool)
                                        ((((+) :num->num->num)
                                          ((((*) :num->num->num)
                                            (p :num)) (y :num)))
                                         (s :num)))
                                       ((((*) :num->num->num) (q :num))
                                        (x :num))))))
                                   ((((,) :num->num->num#num) (x :num))
                                    (y :num)))))))))))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num#num->(num#num->bool)->bool)
                              (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                                (\(f :num#num->num#num).
                                 (((!) :(num->bool)->bool)
                                  (\(x :num).
                                   (((!) :(num->bool)->bool)
                                    (\(y :num).
                                     (((GEQ :num#num->num#num->bool)
                                       ((f :num#num->num#num)
                                        ((((,) :num->num->num#num)
                                          (x :num)) (y :num))))
                                      ((((,) :num->num->num#num)
                                        ((((-) :num->num->num)
                                          ((((+) :num->num->num)
                                            (r :num))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num))))) (x :num)))
                                       ((((-) :num->num->num)
                                         ((((+) :num->num->num)
                                           (s :num))
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num)))))
                                        (y :num)))))))))) (y :num#num)))
                             ((GSPEC :(num#num->bool)->num#num->bool)
                              (\(v :num#num).
                               (((?) :(num->bool)->bool)
                                (\(x :num).
                                 (((?) :(num->bool)->bool)
                                  (\(y :num).
                                   ((((SETSPEC :num#num->bool->num#num->bool)
                                      (v :num#num))
                                     ((((/\) :bool->bool->bool)
                                       ((((IN) :num->(num->bool)->bool)
                                         (x :num))
                                        ((((..) :num->num->num->bool)
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num))))
                                         (r :num))))
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :num->(num->bool)->bool)
                                          (y :num))
                                         ((((..) :num->num->num->bool)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))) (s :num))))
                                       ((((<) :num->num->bool)
                                         ((((+) :num->num->num)
                                           ((((*) :num->num->num)
                                             (q :num)) (x :num)))
                                          (r :num)))
                                        ((((*) :num->num->num)
                                          (p :num)) (y :num))))))
                                    ((((,) :num->num->num#num)
                                      (x :num)) (y :num)))))))))))
                           ((((=) :num#num->num#num->bool)
                             (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                               (\(f :num#num->num#num).
                                (((!) :(num->bool)->bool)
                                 (\(x :num).
                                  (((!) :(num->bool)->bool)
                                   (\(y :num).
                                    (((GEQ :num#num->num#num->bool)
                                      ((f :num#num->num#num)
                                       ((((,) :num->num->num#num)
                                         (x :num)) (y :num))))
                                     ((((,) :num->num->num#num)
                                       ((((-) :num->num->num)
                                         ((((+) :num->num->num)
                                           (r :num))
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num)))))
                                        (x :num)))
                                      ((((-) :num->num->num)
                                        ((((+) :num->num->num)
                                          (s :num))
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num)))))
                                       (y :num))))))))))
                              (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                                (\(f :num#num->num#num).
                                 (((!) :(num->bool)->bool)
                                  (\(x :num).
                                   (((!) :(num->bool)->bool)
                                    (\(y :num).
                                     (((GEQ :num#num->num#num->bool)
                                       ((f :num#num->num#num)
                                        ((((,) :num->num->num#num)
                                          (x :num)) (y :num))))
                                      ((((,) :num->num->num#num)
                                        ((((-) :num->num->num)
                                          ((((+) :num->num->num)
                                            (r :num))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num))))) (x :num)))
                                       ((((-) :num->num->num)
                                         ((((+) :num->num->num)
                                           (s :num))
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num)))))
                                        (y :num)))))))))) (y :num#num))))
                            (y :num#num))))))) [101]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_NUMSEG; PAIR_EQ]),8,13,15,20,23,100;
                      ((((/\) :bool->bool->bool)
                        ((((\/) :bool->bool->bool)
                          ((FINITE :(num#num->bool)->bool)
                           ((GSPEC :(num#num->bool)->num#num->bool)
                            (\(v :num#num).
                             (((?) :(num->bool)->bool)
                              (\(x :num).
                               (((?) :(num->bool)->bool)
                                (\(y :num).
                                 ((((SETSPEC :num#num->bool->num#num->bool)
                                    (v :num#num))
                                   ((((/\) :bool->bool->bool)
                                     ((((IN) :num->(num->bool)->bool)
                                       (x :num))
                                      ((((..) :num->num->num->bool)
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num))))
                                       (r :num))))
                                    ((((/\) :bool->bool->bool)
                                      ((((IN) :num->(num->bool)->bool)
                                        (y :num))
                                       ((((..) :num->num->num->bool)
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num))))
                                        (s :num))))
                                     ((((<) :num->num->bool)
                                       ((((+) :num->num->num)
                                         ((((*) :num->num->num)
                                           (q :num)) (x :num)))
                                        (r :num)))
                                      ((((*) :num->num->num) (p :num))
                                       (y :num))))))
                                  ((((,) :num->num->num#num) (x :num))
                                   (y :num)))))))))))
                         ((FINITE :(num#num->bool)->bool)
                          ((GSPEC :(num#num->bool)->num#num->bool)
                           (\(v :num#num).
                            (((?) :(num->bool)->bool)
                             (\(x :num).
                              (((?) :(num->bool)->bool)
                               (\(y :num).
                                ((((SETSPEC :num#num->bool->num#num->bool)
                                   (v :num#num))
                                  ((((/\) :bool->bool->bool)
                                    ((((IN) :num->(num->bool)->bool)
                                      (x :num))
                                     ((((..) :num->num->num->bool)
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))
                                      (r :num))))
                                   ((((/\) :bool->bool->bool)
                                     ((((IN) :num->(num->bool)->bool)
                                       (y :num))
                                      ((((..) :num->num->num->bool)
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num))))
                                       (s :num))))
                                    ((((<) :num->num->bool)
                                      ((((+) :num->num->num)
                                        ((((*) :num->num->num)
                                          (p :num)) (y :num)))
                                       (s :num)))
                                     ((((*) :num->num->num) (q :num))
                                      (x :num))))))
                                 ((((,) :num->num->num#num) (x :num))
                                  (y :num))))))))))))
                       ((((/\) :bool->bool->bool)
                         (((!) :(num#num->bool)->bool)
                          (\(x :num#num).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :num#num->(num#num->bool)->bool)
                               (x :num#num))
                              ((GSPEC :(num#num->bool)->num#num->bool)
                               (\(v :num#num).
                                (((?) :(num->bool)->bool)
                                 (\(x :num).
                                  (((?) :(num->bool)->bool)
                                   (\(y :num).
                                    ((((SETSPEC :num#num->bool->num#num->bool)
                                       (v :num#num))
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :num->(num->bool)->bool)
                                          (x :num))
                                         ((((..) :num->num->num->bool)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))) (r :num))))
                                       ((((/\) :bool->bool->bool)
                                         ((((IN) :num->(num->bool)->bool)
                                           (y :num))
                                          ((((..) :num->num->num->bool)
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))) (s :num))))
                                        ((((<) :num->num->bool)
                                          ((((+) :num->num->num)
                                            ((((*) :num->num->num)
                                              (q :num)) (x :num)))
                                           (r :num)))
                                         ((((*) :num->num->num)
                                           (p :num)) (y :num))))))
                                     ((((,) :num->num->num#num)
                                       (x :num)) (y :num)))))))))))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num#num->(num#num->bool)->bool)
                                (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                                  (\(f :num#num->num#num).
                                   (((!) :(num->bool)->bool)
                                    (\(x :num).
                                     (((!) :(num->bool)->bool)
                                      (\(y :num).
                                       (((GEQ :num#num->num#num->bool)
                                         ((f :num#num->num#num)
                                          ((((,) :num->num->num#num)
                                            (x :num)) (y :num))))
                                        ((((,) :num->num->num#num)
                                          ((((-) :num->num->num)
                                            ((((+) :num->num->num)
                                              (r :num))
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num)
                                               (_0 :num))))) (x :num)))
                                         ((((-) :num->num->num)
                                           ((((+) :num->num->num)
                                             (s :num))
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num))))) (y :num))))))))))
                                 (x :num#num)))
                               ((GSPEC :(num#num->bool)->num#num->bool)
                                (\(v :num#num).
                                 (((?) :(num->bool)->bool)
                                  (\(x :num).
                                   (((?) :(num->bool)->bool)
                                    (\(y :num).
                                     ((((SETSPEC :num#num->bool->num#num->bool)
                                        (v :num#num))
                                       ((((/\) :bool->bool->bool)
                                         ((((IN) :num->(num->bool)->bool)
                                           (x :num))
                                          ((((..) :num->num->num->bool)
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))) (r :num))))
                                        ((((/\) :bool->bool->bool)
                                          ((((IN) :num->(num->bool)->bool)
                                            (y :num))
                                           ((((..) :num->num->num->bool)
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num)
                                               (_0 :num)))) (s :num))))
                                         ((((<) :num->num->bool)
                                           ((((+) :num->num->num)
                                             ((((*) :num->num->num)
                                               (p :num)) (y :num)))
                                            (s :num)))
                                          ((((*) :num->num->num)
                                            (q :num)) (x :num))))))
                                      ((((,) :num->num->num#num)
                                        (x :num)) (y :num)))))))))))
                             ((((=) :num#num->num#num->bool)
                               (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                                 (\(f :num#num->num#num).
                                  (((!) :(num->bool)->bool)
                                   (\(x :num).
                                    (((!) :(num->bool)->bool)
                                     (\(y :num).
                                      (((GEQ :num#num->num#num->bool)
                                        ((f :num#num->num#num)
                                         ((((,) :num->num->num#num)
                                           (x :num)) (y :num))))
                                       ((((,) :num->num->num#num)
                                         ((((-) :num->num->num)
                                           ((((+) :num->num->num)
                                             (r :num))
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num))))) (x :num)))
                                        ((((-) :num->num->num)
                                          ((((+) :num->num->num)
                                            (s :num))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num))))) (y :num))))))))))
                                (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                                  (\(f :num#num->num#num).
                                   (((!) :(num->bool)->bool)
                                    (\(x :num).
                                     (((!) :(num->bool)->bool)
                                      (\(y :num).
                                       (((GEQ :num#num->num#num->bool)
                                         ((f :num#num->num#num)
                                          ((((,) :num->num->num#num)
                                            (x :num)) (y :num))))
                                        ((((,) :num->num->num#num)
                                          ((((-) :num->num->num)
                                            ((((+) :num->num->num)
                                              (r :num))
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num)
                                               (_0 :num))))) (x :num)))
                                         ((((-) :num->num->num)
                                           ((((+) :num->num->num)
                                             (s :num))
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num))))) (y :num))))))))))
                                 (x :num#num)))) (x :num#num)))))))
                        (((!) :(num#num->bool)->bool)
                         (\(y :num#num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num#num->(num#num->bool)->bool)
                              (y :num#num))
                             ((GSPEC :(num#num->bool)->num#num->bool)
                              (\(v :num#num).
                               (((?) :(num->bool)->bool)
                                (\(x :num).
                                 (((?) :(num->bool)->bool)
                                  (\(y :num).
                                   ((((SETSPEC :num#num->bool->num#num->bool)
                                      (v :num#num))
                                     ((((/\) :bool->bool->bool)
                                       ((((IN) :num->(num->bool)->bool)
                                         (x :num))
                                        ((((..) :num->num->num->bool)
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num))))
                                         (r :num))))
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :num->(num->bool)->bool)
                                          (y :num))
                                         ((((..) :num->num->num->bool)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))) (s :num))))
                                       ((((<) :num->num->bool)
                                         ((((+) :num->num->num)
                                           ((((*) :num->num->num)
                                             (p :num)) (y :num)))
                                          (s :num)))
                                        ((((*) :num->num->num)
                                          (q :num)) (x :num))))))
                                    ((((,) :num->num->num#num)
                                      (x :num)) (y :num)))))))))))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num#num->(num#num->bool)->bool)
                               (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                                 (\(f :num#num->num#num).
                                  (((!) :(num->bool)->bool)
                                   (\(x :num).
                                    (((!) :(num->bool)->bool)
                                     (\(y :num).
                                      (((GEQ :num#num->num#num->bool)
                                        ((f :num#num->num#num)
                                         ((((,) :num->num->num#num)
                                           (x :num)) (y :num))))
                                       ((((,) :num->num->num#num)
                                         ((((-) :num->num->num)
                                           ((((+) :num->num->num)
                                             (r :num))
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num))))) (x :num)))
                                        ((((-) :num->num->num)
                                          ((((+) :num->num->num)
                                            (s :num))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num))))) (y :num))))))))))
                                (y :num#num)))
                              ((GSPEC :(num#num->bool)->num#num->bool)
                               (\(v :num#num).
                                (((?) :(num->bool)->bool)
                                 (\(x :num).
                                  (((?) :(num->bool)->bool)
                                   (\(y :num).
                                    ((((SETSPEC :num#num->bool->num#num->bool)
                                       (v :num#num))
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :num->(num->bool)->bool)
                                          (x :num))
                                         ((((..) :num->num->num->bool)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))) (r :num))))
                                       ((((/\) :bool->bool->bool)
                                         ((((IN) :num->(num->bool)->bool)
                                           (y :num))
                                          ((((..) :num->num->num->bool)
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))) (s :num))))
                                        ((((<) :num->num->bool)
                                          ((((+) :num->num->num)
                                            ((((*) :num->num->num)
                                              (q :num)) (x :num)))
                                           (r :num)))
                                         ((((*) :num->num->num)
                                           (p :num)) (y :num))))))
                                     ((((,) :num->num->num#num)
                                       (x :num)) (y :num)))))))))))
                            ((((=) :num#num->num#num->bool)
                              (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                                (\(f :num#num->num#num).
                                 (((!) :(num->bool)->bool)
                                  (\(x :num).
                                   (((!) :(num->bool)->bool)
                                    (\(y :num).
                                     (((GEQ :num#num->num#num->bool)
                                       ((f :num#num->num#num)
                                        ((((,) :num->num->num#num)
                                          (x :num)) (y :num))))
                                      ((((,) :num->num->num#num)
                                        ((((-) :num->num->num)
                                          ((((+) :num->num->num)
                                            (r :num))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num))))) (x :num)))
                                       ((((-) :num->num->num)
                                         ((((+) :num->num->num)
                                           (s :num))
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num)))))
                                        (y :num))))))))))
                               (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                                 (\(f :num#num->num#num).
                                  (((!) :(num->bool)->bool)
                                   (\(x :num).
                                    (((!) :(num->bool)->bool)
                                     (\(y :num).
                                      (((GEQ :num#num->num#num->bool)
                                        ((f :num#num->num#num)
                                         ((((,) :num->num->num#num)
                                           (x :num)) (y :num))))
                                       ((((,) :num->num->num#num)
                                         ((((-) :num->num->num)
                                           ((((+) :num->num->num)
                                             (r :num))
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num))))) (x :num)))
                                        ((((-) :num->num->num)
                                          ((((+) :num->num->num)
                                            (s :num))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num))))) (y :num))))))))))
                                (y :num#num)))) (y :num#num)))))))) [102]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (exec_tactic "let flemma =\n  prove\n    ((parse_term \"!r s p. FINITE {x,y | x IN 1..r /\\\\ y IN 1..s /\\\\ p x y}\"),\n      (then_\n         (then_\n            (then_ (then_ (REPEAT GEN_TAC) (MATCH_MP_TAC FINITE_SUBSET))\n               (EXISTS_TAC (parse_term \"(1..r) CROSS (1..s)\")))\n            (REWRITE_TAC [FINITE_CROSS_EQ; FINITE_NUMSEG]))\n         (SIMP_TAC [SUBSET; FORALL_IN_GSPEC; IN_CROSS]))) in\nREWRITE_TAC [flemma]"),8,13,15,20,23,101;
                      (((?) :((num#num->num#num)->bool)->bool)
                       (\(f :num#num->num#num).
                        (((?) :((num#num->num#num)->bool)->bool)
                         (\(g :num#num->num#num).
                          ((((/\) :bool->bool->bool)
                            ((((\/) :bool->bool->bool)
                              ((FINITE :(num#num->bool)->bool)
                               ((GSPEC :(num#num->bool)->num#num->bool)
                                (\(v :num#num).
                                 (((?) :(num->bool)->bool)
                                  (\(x :num).
                                   (((?) :(num->bool)->bool)
                                    (\(y :num).
                                     ((((SETSPEC :num#num->bool->num#num->bool)
                                        (v :num#num))
                                       ((((/\) :bool->bool->bool)
                                         ((((IN) :num->(num->bool)->bool)
                                           (x :num))
                                          ((((..) :num->num->num->bool)
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))) (r :num))))
                                        ((((/\) :bool->bool->bool)
                                          ((((IN) :num->(num->bool)->bool)
                                            (y :num))
                                           ((((..) :num->num->num->bool)
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num)
                                               (_0 :num)))) (s :num))))
                                         ((((<) :num->num->bool)
                                           ((((+) :num->num->num)
                                             ((((*) :num->num->num)
                                               (q :num)) (x :num)))
                                            (r :num)))
                                          ((((*) :num->num->num)
                                            (p :num)) (y :num))))))
                                      ((((,) :num->num->num#num)
                                        (x :num)) (y :num)))))))))))
                             ((FINITE :(num#num->bool)->bool)
                              ((GSPEC :(num#num->bool)->num#num->bool)
                               (\(v :num#num).
                                (((?) :(num->bool)->bool)
                                 (\(x :num).
                                  (((?) :(num->bool)->bool)
                                   (\(y :num).
                                    ((((SETSPEC :num#num->bool->num#num->bool)
                                       (v :num#num))
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :num->(num->bool)->bool)
                                          (x :num))
                                         ((((..) :num->num->num->bool)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))) (r :num))))
                                       ((((/\) :bool->bool->bool)
                                         ((((IN) :num->(num->bool)->bool)
                                           (y :num))
                                          ((((..) :num->num->num->bool)
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))) (s :num))))
                                        ((((<) :num->num->bool)
                                          ((((+) :num->num->num)
                                            ((((*) :num->num->num)
                                              (p :num)) (y :num)))
                                           (s :num)))
                                         ((((*) :num->num->num)
                                           (q :num)) (x :num))))))
                                     ((((,) :num->num->num#num)
                                       (x :num)) (y :num))))))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num#num->bool)->bool)
                              (\(x :num#num).
                               ((((==>) :bool->bool->bool)
                                 ((((IN) :num#num->(num#num->bool)->bool)
                                   (x :num#num))
                                  ((GSPEC :(num#num->bool)->num#num->bool)
                                   (\(v :num#num).
                                    (((?) :(num->bool)->bool)
                                     (\(x :num).
                                      (((?) :(num->bool)->bool)
                                       (\(y :num).
                                        ((((SETSPEC :num#num->bool->num#num->bool)
                                           (v :num#num))
                                          ((((/\) :bool->bool->bool)
                                            ((((IN) :num->(num->bool)->bool)
                                              (x :num))
                                             ((((..) :num->num->num->bool)
                                               ((NUMERAL :num->num)
                                                ((BIT1 :num->num)
                                                 (_0 :num)))) (r :num))))
                                           ((((/\) :bool->bool->bool)
                                             ((((IN) :num->(num->bool)->bool)
                                               (y :num))
                                              ((((..) :num->num->num->bool)
                                                ((NUMERAL :num->num)
                                                 ((BIT1 :num->num)
                                                  (_0 :num))))
                                               (s :num))))
                                            ((((<) :num->num->bool)
                                              ((((+) :num->num->num)
                                                ((((*) :num->num->num)
                                                  (q :num)) (x :num)))
                                               (r :num)))
                                             ((((*) :num->num->num)
                                               (p :num)) (y :num))))))
                                         ((((,) :num->num->num#num)
                                           (x :num)) (y :num)))))))))))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num#num->(num#num->bool)->bool)
                                    ((f :num#num->num#num)
                                     (x :num#num)))
                                   ((GSPEC :(num#num->bool)->num#num->bool)
                                    (\(v :num#num).
                                     (((?) :(num->bool)->bool)
                                      (\(x :num).
                                       (((?) :(num->bool)->bool)
                                        (\(y :num).
                                         ((((SETSPEC :num#num->bool->num#num->bool)
                                            (v :num#num))
                                           ((((/\) :bool->bool->bool)
                                             ((((IN) :num->(num->bool)->bool)
                                               (x :num))
                                              ((((..) :num->num->num->bool)
                                                ((NUMERAL :num->num)
                                                 ((BIT1 :num->num)
                                                  (_0 :num))))
                                               (r :num))))
                                            ((((/\) :bool->bool->bool)
                                              ((((IN) :num->(num->bool)->bool)
                                                (y :num))
                                               ((((..) :num->num->num->bool)
                                                 ((NUMERAL :num->num)
                                                  ((BIT1 :num->num)
                                                   (_0 :num))))
                                                (s :num))))
                                             ((((<) :num->num->bool)
                                               ((((+) :num->num->num)
                                                 ((((*) :num->num->num)
                                                   (p :num)) (y :num)))
                                                (s :num)))
                                              ((((*) :num->num->num)
                                                (q :num)) (x :num))))))
                                          ((((,) :num->num->num#num)
                                            (x :num)) (y :num)))))))))))
                                 ((((=) :num#num->num#num->bool)
                                   ((g :num#num->num#num)
                                    ((f :num#num->num#num)
                                     (x :num#num)))) (x :num#num)))))))
                            (((!) :(num#num->bool)->bool)
                             (\(y :num#num).
                              ((((==>) :bool->bool->bool)
                                ((((IN) :num#num->(num#num->bool)->bool)
                                  (y :num#num))
                                 ((GSPEC :(num#num->bool)->num#num->bool)
                                  (\(v :num#num).
                                   (((?) :(num->bool)->bool)
                                    (\(x :num).
                                     (((?) :(num->bool)->bool)
                                      (\(y :num).
                                       ((((SETSPEC :num#num->bool->num#num->bool)
                                          (v :num#num))
                                         ((((/\) :bool->bool->bool)
                                           ((((IN) :num->(num->bool)->bool)
                                             (x :num))
                                            ((((..) :num->num->num->bool)
                                              ((NUMERAL :num->num)
                                               ((BIT1 :num->num)
                                                (_0 :num)))) (r :num))))
                                          ((((/\) :bool->bool->bool)
                                            ((((IN) :num->(num->bool)->bool)
                                              (y :num))
                                             ((((..) :num->num->num->bool)
                                               ((NUMERAL :num->num)
                                                ((BIT1 :num->num)
                                                 (_0 :num)))) (s :num))))
                                           ((((<) :num->num->bool)
                                             ((((+) :num->num->num)
                                               ((((*) :num->num->num)
                                                 (p :num)) (y :num)))
                                              (s :num)))
                                            ((((*) :num->num->num)
                                              (q :num)) (x :num))))))
                                        ((((,) :num->num->num#num)
                                          (x :num)) (y :num)))))))))))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num#num->(num#num->bool)->bool)
                                   ((g :num#num->num#num) (y :num#num)))
                                  ((GSPEC :(num#num->bool)->num#num->bool)
                                   (\(v :num#num).
                                    (((?) :(num->bool)->bool)
                                     (\(x :num).
                                      (((?) :(num->bool)->bool)
                                       (\(y :num).
                                        ((((SETSPEC :num#num->bool->num#num->bool)
                                           (v :num#num))
                                          ((((/\) :bool->bool->bool)
                                            ((((IN) :num->(num->bool)->bool)
                                              (x :num))
                                             ((((..) :num->num->num->bool)
                                               ((NUMERAL :num->num)
                                                ((BIT1 :num->num)
                                                 (_0 :num)))) (r :num))))
                                           ((((/\) :bool->bool->bool)
                                             ((((IN) :num->(num->bool)->bool)
                                               (y :num))
                                              ((((..) :num->num->num->bool)
                                                ((NUMERAL :num->num)
                                                 ((BIT1 :num->num)
                                                  (_0 :num))))
                                               (s :num))))
                                            ((((<) :num->num->bool)
                                              ((((+) :num->num->num)
                                                ((((*) :num->num->num)
                                                  (q :num)) (x :num)))
                                               (r :num)))
                                             ((((*) :num->num->num)
                                               (p :num)) (y :num))))))
                                         ((((,) :num->num->num#num)
                                           (x :num)) (y :num)))))))))))
                                ((((=) :num#num->num#num->bool)
                                  ((f :num#num->num#num)
                                   ((g :num#num->num#num) (y :num#num))))
                                 (y :num#num)))))))))))) [103]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (EXISTS_TAC (parse_term "\\(x,y). (r + 1) - x,(s + 1) - y"))),8,13,15,20,23,102;
                      (CARD:(num#num->bool)->num)
                      {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                         (y:num) IN 1..(s:num) /\
                                         (q:num) * (x:num) + (r:num) <
                                         (p:num) * (y:num)} =
                      (CARD:(num#num->bool)->num)
                      {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                         (y:num) IN 1..(s:num) /\
                                         (p:num) * (y:num) + (s:num) <
                                         (q:num) * (x:num)} [104]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC BIJECTIONS_CARD_EQ),8,13,15,20,23,103;
                      ((((/\) :bool->bool->bool)
                        ((((=) :(num#num->bool)->(num#num->bool)->bool)
                          ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
                            ((GSPEC :(num#num->bool)->num#num->bool)
                             (\(v :num#num).
                              (((?) :(num->bool)->bool)
                               (\(x :num).
                                (((?) :(num->bool)->bool)
                                 (\(y :num).
                                  ((((SETSPEC :num#num->bool->num#num->bool)
                                     (v :num#num))
                                    ((((/\) :bool->bool->bool)
                                      ((((IN) :num->(num->bool)->bool)
                                        (x :num))
                                       ((((..) :num->num->num->bool)
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num))))
                                        (r :num))))
                                     ((((/\) :bool->bool->bool)
                                       ((((IN) :num->(num->bool)->bool)
                                         (y :num))
                                        ((((..) :num->num->num->bool)
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num))))
                                         (s :num))))
                                      ((((/\) :bool->bool->bool)
                                        ((((<) :num->num->bool)
                                          ((((*) :num->num->num)
                                            (p :num)) (y :num)))
                                         ((((*) :num->num->num)
                                           (q :num)) (x :num))))
                                       ((((<=) :num->num->bool)
                                         ((((*) :num->num->num)
                                           (q :num)) (x :num)))
                                        ((((+) :num->num->num)
                                          ((((*) :num->num->num)
                                            (p :num)) (y :num)))
                                         (s :num)))))))
                                   ((((,) :num->num->num#num) (x :num))
                                    (y :num))))))))))
                           ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
                             ((GSPEC :(num#num->bool)->num#num->bool)
                              (\(v :num#num).
                               (((?) :(num->bool)->bool)
                                (\(x :num).
                                 (((?) :(num->bool)->bool)
                                  (\(y :num).
                                   ((((SETSPEC :num#num->bool->num#num->bool)
                                      (v :num#num))
                                     ((((/\) :bool->bool->bool)
                                       ((((IN) :num->(num->bool)->bool)
                                         (x :num))
                                        ((((..) :num->num->num->bool)
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num))))
                                         (r :num))))
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :num->(num->bool)->bool)
                                          (y :num))
                                         ((((..) :num->num->num->bool)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))) (s :num))))
                                       ((((<) :num->num->bool)
                                         ((((+) :num->num->num)
                                           ((((*) :num->num->num)
                                             (q :num)) (x :num)))
                                          (r :num)))
                                        ((((*) :num->num->num)
                                          (p :num)) (y :num))))))
                                    ((((,) :num->num->num#num)
                                      (x :num)) (y :num))))))))))
                            ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
                              ((GSPEC :(num#num->bool)->num#num->bool)
                               (\(v :num#num).
                                (((?) :(num->bool)->bool)
                                 (\(x :num).
                                  (((?) :(num->bool)->bool)
                                   (\(y :num).
                                    ((((SETSPEC :num#num->bool->num#num->bool)
                                       (v :num#num))
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :num->(num->bool)->bool)
                                          (x :num))
                                         ((((..) :num->num->num->bool)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))) (r :num))))
                                       ((((/\) :bool->bool->bool)
                                         ((((IN) :num->(num->bool)->bool)
                                           (y :num))
                                          ((((..) :num->num->num->bool)
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))) (s :num))))
                                        ((((<) :num->num->bool)
                                          ((((+) :num->num->num)
                                            ((((*) :num->num->num)
                                              (p :num)) (y :num)))
                                           (s :num)))
                                         ((((*) :num->num->num)
                                           (q :num)) (x :num))))))
                                     ((((,) :num->num->num#num)
                                       (x :num)) (y :num))))))))))
                             ((GSPEC :(num#num->bool)->num#num->bool)
                              (\(v :num#num).
                               (((?) :(num->bool)->bool)
                                (\(x :num).
                                 (((?) :(num->bool)->bool)
                                  (\(y :num).
                                   ((((SETSPEC :num#num->bool->num#num->bool)
                                      (v :num#num))
                                     ((((/\) :bool->bool->bool)
                                       ((((IN) :num->(num->bool)->bool)
                                         (x :num))
                                        ((((..) :num->num->num->bool)
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num))))
                                         (r :num))))
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :num->(num->bool)->bool)
                                          (y :num))
                                         ((((..) :num->num->num->bool)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))) (s :num))))
                                       ((((/\) :bool->bool->bool)
                                         ((((<) :num->num->bool)
                                           ((((*) :num->num->num)
                                             (q :num)) (x :num)))
                                          ((((*) :num->num->num)
                                            (p :num)) (y :num))))
                                        ((((<=) :num->num->bool)
                                          ((((*) :num->num->num)
                                            (p :num)) (y :num)))
                                         ((((+) :num->num->num)
                                           ((((*) :num->num->num)
                                             (q :num)) (x :num)))
                                          (r :num)))))))
                                    ((((,) :num->num->num#num)
                                      (x :num)) (y :num)))))))))))))
                         ((((CROSS) :(num->bool)->(num->bool)->num#num->bool)
                           ((((..) :num->num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (r :num)))
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (s :num)))))
                       ((((/\) :bool->bool->bool)
                         (((PAIRWISE :((num#num->bool)->(num#num->bool)->bool)->(num#num->bool)list->bool)
                           (DISJOINT :(num#num->bool)->(num#num->bool)->bool))
                          (((CONS :(num#num->bool)->(num#num->bool)list->(num#num->bool)list)
                            ((GSPEC :(num#num->bool)->num#num->bool)
                             (\(v :num#num).
                              (((?) :(num->bool)->bool)
                               (\(x :num).
                                (((?) :(num->bool)->bool)
                                 (\(y :num).
                                  ((((SETSPEC :num#num->bool->num#num->bool)
                                     (v :num#num))
                                    ((((/\) :bool->bool->bool)
                                      ((((IN) :num->(num->bool)->bool)
                                        (x :num))
                                       ((((..) :num->num->num->bool)
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num))))
                                        (r :num))))
                                     ((((/\) :bool->bool->bool)
                                       ((((IN) :num->(num->bool)->bool)
                                         (y :num))
                                        ((((..) :num->num->num->bool)
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num))))
                                         (s :num))))
                                      ((((/\) :bool->bool->bool)
                                        ((((<) :num->num->bool)
                                          ((((*) :num->num->num)
                                            (p :num)) (y :num)))
                                         ((((*) :num->num->num)
                                           (q :num)) (x :num))))
                                       ((((<=) :num->num->bool)
                                         ((((*) :num->num->num)
                                           (q :num)) (x :num)))
                                        ((((+) :num->num->num)
                                          ((((*) :num->num->num)
                                            (p :num)) (y :num)))
                                         (s :num)))))))
                                   ((((,) :num->num->num#num) (x :num))
                                    (y :num))))))))))
                           (((CONS :(num#num->bool)->(num#num->bool)list->(num#num->bool)list)
                             ((GSPEC :(num#num->bool)->num#num->bool)
                              (\(v :num#num).
                               (((?) :(num->bool)->bool)
                                (\(x :num).
                                 (((?) :(num->bool)->bool)
                                  (\(y :num).
                                   ((((SETSPEC :num#num->bool->num#num->bool)
                                      (v :num#num))
                                     ((((/\) :bool->bool->bool)
                                       ((((IN) :num->(num->bool)->bool)
                                         (x :num))
                                        ((((..) :num->num->num->bool)
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num))))
                                         (r :num))))
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :num->(num->bool)->bool)
                                          (y :num))
                                         ((((..) :num->num->num->bool)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))) (s :num))))
                                       ((((<) :num->num->bool)
                                         ((((+) :num->num->num)
                                           ((((*) :num->num->num)
                                             (q :num)) (x :num)))
                                          (r :num)))
                                        ((((*) :num->num->num)
                                          (p :num)) (y :num))))))
                                    ((((,) :num->num->num#num)
                                      (x :num)) (y :num))))))))))
                            (((CONS :(num#num->bool)->(num#num->bool)list->(num#num->bool)list)
                              ((GSPEC :(num#num->bool)->num#num->bool)
                               (\(v :num#num).
                                (((?) :(num->bool)->bool)
                                 (\(x :num).
                                  (((?) :(num->bool)->bool)
                                   (\(y :num).
                                    ((((SETSPEC :num#num->bool->num#num->bool)
                                       (v :num#num))
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :num->(num->bool)->bool)
                                          (x :num))
                                         ((((..) :num->num->num->bool)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))) (r :num))))
                                       ((((/\) :bool->bool->bool)
                                         ((((IN) :num->(num->bool)->bool)
                                           (y :num))
                                          ((((..) :num->num->num->bool)
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))) (s :num))))
                                        ((((<) :num->num->bool)
                                          ((((+) :num->num->num)
                                            ((((*) :num->num->num)
                                              (p :num)) (y :num)))
                                           (s :num)))
                                         ((((*) :num->num->num)
                                           (q :num)) (x :num))))))
                                     ((((,) :num->num->num#num)
                                       (x :num)) (y :num))))))))))
                             (((CONS :(num#num->bool)->(num#num->bool)list->(num#num->bool)list)
                               ((GSPEC :(num#num->bool)->num#num->bool)
                                (\(v :num#num).
                                 (((?) :(num->bool)->bool)
                                  (\(x :num).
                                   (((?) :(num->bool)->bool)
                                    (\(y :num).
                                     ((((SETSPEC :num#num->bool->num#num->bool)
                                        (v :num#num))
                                       ((((/\) :bool->bool->bool)
                                         ((((IN) :num->(num->bool)->bool)
                                           (x :num))
                                          ((((..) :num->num->num->bool)
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))) (r :num))))
                                        ((((/\) :bool->bool->bool)
                                          ((((IN) :num->(num->bool)->bool)
                                            (y :num))
                                           ((((..) :num->num->num->bool)
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num)
                                               (_0 :num)))) (s :num))))
                                         ((((/\) :bool->bool->bool)
                                           ((((<) :num->num->bool)
                                             ((((*) :num->num->num)
                                               (q :num)) (x :num)))
                                            ((((*) :num->num->num)
                                              (p :num)) (y :num))))
                                          ((((<=) :num->num->bool)
                                            ((((*) :num->num->num)
                                              (p :num)) (y :num)))
                                           ((((+) :num->num->num)
                                             ((((*) :num->num->num)
                                               (q :num)) (x :num)))
                                            (r :num)))))))
                                      ((((,) :num->num->num#num)
                                        (x :num)) (y :num))))))))))
                              (NIL :(num#num->bool)list)))))))
                        ((((=) :num->num->bool)
                          ((CARD :(num#num->bool)->num)
                           ((GSPEC :(num#num->bool)->num#num->bool)
                            (\(v :num#num).
                             (((?) :(num->bool)->bool)
                              (\(x :num).
                               (((?) :(num->bool)->bool)
                                (\(y :num).
                                 ((((SETSPEC :num#num->bool->num#num->bool)
                                    (v :num#num))
                                   ((((/\) :bool->bool->bool)
                                     ((((IN) :num->(num->bool)->bool)
                                       (x :num))
                                      ((((..) :num->num->num->bool)
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num))))
                                       (r :num))))
                                    ((((/\) :bool->bool->bool)
                                      ((((IN) :num->(num->bool)->bool)
                                        (y :num))
                                       ((((..) :num->num->num->bool)
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num))))
                                        (s :num))))
                                     ((((<) :num->num->bool)
                                       ((((+) :num->num->num)
                                         ((((*) :num->num->num)
                                           (q :num)) (x :num)))
                                        (r :num)))
                                      ((((*) :num->num->num) (p :num))
                                       (y :num))))))
                                  ((((,) :num->num->num#num) (x :num))
                                   (y :num)))))))))))
                         ((CARD :(num#num->bool)->num)
                          ((GSPEC :(num#num->bool)->num#num->bool)
                           (\(v :num#num).
                            (((?) :(num->bool)->bool)
                             (\(x :num).
                              (((?) :(num->bool)->bool)
                               (\(y :num).
                                ((((SETSPEC :num#num->bool->num#num->bool)
                                   (v :num#num))
                                  ((((/\) :bool->bool->bool)
                                    ((((IN) :num->(num->bool)->bool)
                                      (x :num))
                                     ((((..) :num->num->num->bool)
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))
                                      (r :num))))
                                   ((((/\) :bool->bool->bool)
                                     ((((IN) :num->(num->bool)->bool)
                                       (y :num))
                                      ((((..) :num->num->num->bool)
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num))))
                                       (s :num))))
                                    ((((<) :num->num->bool)
                                      ((((+) :num->num->num)
                                        ((((*) :num->num->num)
                                          (p :num)) (y :num)))
                                       (s :num)))
                                     ((((*) :num->num->num) (q :num))
                                      (x :num))))))
                                 ((((,) :num->num->num#num) (x :num))
                                  (y :num))))))))))))) [105]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),8,13,15,20,23,53,55,104;
                      (((?) :((num#num->bool)->bool)->bool)
                       (\(c :num#num->bool).
                        ((((/\) :bool->bool->bool)
                          ((((=) :(num#num->bool)->(num#num->bool)->bool)
                            ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
                              ((GSPEC :(num#num->bool)->num#num->bool)
                               (\(v :num#num).
                                (((?) :(num->bool)->bool)
                                 (\(x :num).
                                  (((?) :(num->bool)->bool)
                                   (\(y :num).
                                    ((((SETSPEC :num#num->bool->num#num->bool)
                                       (v :num#num))
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :num->(num->bool)->bool)
                                          (x :num))
                                         ((((..) :num->num->num->bool)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))) (r :num))))
                                       ((((/\) :bool->bool->bool)
                                         ((((IN) :num->(num->bool)->bool)
                                           (y :num))
                                          ((((..) :num->num->num->bool)
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))) (s :num))))
                                        ((((/\) :bool->bool->bool)
                                          ((((<) :num->num->bool)
                                            ((((*) :num->num->num)
                                              (p :num)) (y :num)))
                                           ((((*) :num->num->num)
                                             (q :num)) (x :num))))
                                         ((((<=) :num->num->bool)
                                           ((((*) :num->num->num)
                                             (q :num)) (x :num)))
                                          ((((+) :num->num->num)
                                            ((((*) :num->num->num)
                                              (p :num)) (y :num)))
                                           (s :num)))))))
                                     ((((,) :num->num->num#num)
                                       (x :num)) (y :num))))))))))
                             ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
                               ((GSPEC :(num#num->bool)->num#num->bool)
                                (\(v :num#num).
                                 (((?) :(num->bool)->bool)
                                  (\(x :num).
                                   (((?) :(num->bool)->bool)
                                    (\(y :num).
                                     ((((SETSPEC :num#num->bool->num#num->bool)
                                        (v :num#num))
                                       ((((/\) :bool->bool->bool)
                                         ((((IN) :num->(num->bool)->bool)
                                           (x :num))
                                          ((((..) :num->num->num->bool)
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))) (r :num))))
                                        ((((/\) :bool->bool->bool)
                                          ((((IN) :num->(num->bool)->bool)
                                            (y :num))
                                           ((((..) :num->num->num->bool)
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num)
                                               (_0 :num)))) (s :num))))
                                         ((((<) :num->num->bool)
                                           ((((+) :num->num->num)
                                             ((((*) :num->num->num)
                                               (q :num)) (x :num)))
                                            (r :num)))
                                          ((((*) :num->num->num)
                                            (p :num)) (y :num))))))
                                      ((((,) :num->num->num#num)
                                        (x :num)) (y :num))))))))))
                              ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
                                (c :num#num->bool))
                               ((GSPEC :(num#num->bool)->num#num->bool)
                                (\(v :num#num).
                                 (((?) :(num->bool)->bool)
                                  (\(x :num).
                                   (((?) :(num->bool)->bool)
                                    (\(y :num).
                                     ((((SETSPEC :num#num->bool->num#num->bool)
                                        (v :num#num))
                                       ((((/\) :bool->bool->bool)
                                         ((((IN) :num->(num->bool)->bool)
                                           (x :num))
                                          ((((..) :num->num->num->bool)
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))) (r :num))))
                                        ((((/\) :bool->bool->bool)
                                          ((((IN) :num->(num->bool)->bool)
                                            (y :num))
                                           ((((..) :num->num->num->bool)
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num)
                                               (_0 :num)))) (s :num))))
                                         ((((/\) :bool->bool->bool)
                                           ((((<) :num->num->bool)
                                             ((((*) :num->num->num)
                                               (q :num)) (x :num)))
                                            ((((*) :num->num->num)
                                              (p :num)) (y :num))))
                                          ((((<=) :num->num->bool)
                                            ((((*) :num->num->num)
                                              (p :num)) (y :num)))
                                           ((((+) :num->num->num)
                                             ((((*) :num->num->num)
                                               (q :num)) (x :num)))
                                            (r :num)))))))
                                      ((((,) :num->num->num#num)
                                        (x :num)) (y :num)))))))))))))
                           ((((CROSS) :(num->bool)->(num->bool)->num#num->bool)
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (r :num)))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))) (s :num)))))
                         ((((/\) :bool->bool->bool)
                           (((PAIRWISE :((num#num->bool)->(num#num->bool)->bool)->(num#num->bool)list->bool)
                             (DISJOINT :(num#num->bool)->(num#num->bool)->bool))
                            (((CONS :(num#num->bool)->(num#num->bool)list->(num#num->bool)list)
                              ((GSPEC :(num#num->bool)->num#num->bool)
                               (\(v :num#num).
                                (((?) :(num->bool)->bool)
                                 (\(x :num).
                                  (((?) :(num->bool)->bool)
                                   (\(y :num).
                                    ((((SETSPEC :num#num->bool->num#num->bool)
                                       (v :num#num))
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :num->(num->bool)->bool)
                                          (x :num))
                                         ((((..) :num->num->num->bool)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))) (r :num))))
                                       ((((/\) :bool->bool->bool)
                                         ((((IN) :num->(num->bool)->bool)
                                           (y :num))
                                          ((((..) :num->num->num->bool)
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))) (s :num))))
                                        ((((/\) :bool->bool->bool)
                                          ((((<) :num->num->bool)
                                            ((((*) :num->num->num)
                                              (p :num)) (y :num)))
                                           ((((*) :num->num->num)
                                             (q :num)) (x :num))))
                                         ((((<=) :num->num->bool)
                                           ((((*) :num->num->num)
                                             (q :num)) (x :num)))
                                          ((((+) :num->num->num)
                                            ((((*) :num->num->num)
                                              (p :num)) (y :num)))
                                           (s :num)))))))
                                     ((((,) :num->num->num#num)
                                       (x :num)) (y :num))))))))))
                             (((CONS :(num#num->bool)->(num#num->bool)list->(num#num->bool)list)
                               ((GSPEC :(num#num->bool)->num#num->bool)
                                (\(v :num#num).
                                 (((?) :(num->bool)->bool)
                                  (\(x :num).
                                   (((?) :(num->bool)->bool)
                                    (\(y :num).
                                     ((((SETSPEC :num#num->bool->num#num->bool)
                                        (v :num#num))
                                       ((((/\) :bool->bool->bool)
                                         ((((IN) :num->(num->bool)->bool)
                                           (x :num))
                                          ((((..) :num->num->num->bool)
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))) (r :num))))
                                        ((((/\) :bool->bool->bool)
                                          ((((IN) :num->(num->bool)->bool)
                                            (y :num))
                                           ((((..) :num->num->num->bool)
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num)
                                               (_0 :num)))) (s :num))))
                                         ((((<) :num->num->bool)
                                           ((((+) :num->num->num)
                                             ((((*) :num->num->num)
                                               (q :num)) (x :num)))
                                            (r :num)))
                                          ((((*) :num->num->num)
                                            (p :num)) (y :num))))))
                                      ((((,) :num->num->num#num)
                                        (x :num)) (y :num))))))))))
                              (((CONS :(num#num->bool)->(num#num->bool)list->(num#num->bool)list)
                                (c :num#num->bool))
                               (((CONS :(num#num->bool)->(num#num->bool)list->(num#num->bool)list)
                                 ((GSPEC :(num#num->bool)->num#num->bool)
                                  (\(v :num#num).
                                   (((?) :(num->bool)->bool)
                                    (\(x :num).
                                     (((?) :(num->bool)->bool)
                                      (\(y :num).
                                       ((((SETSPEC :num#num->bool->num#num->bool)
                                          (v :num#num))
                                         ((((/\) :bool->bool->bool)
                                           ((((IN) :num->(num->bool)->bool)
                                             (x :num))
                                            ((((..) :num->num->num->bool)
                                              ((NUMERAL :num->num)
                                               ((BIT1 :num->num)
                                                (_0 :num)))) (r :num))))
                                          ((((/\) :bool->bool->bool)
                                            ((((IN) :num->(num->bool)->bool)
                                              (y :num))
                                             ((((..) :num->num->num->bool)
                                               ((NUMERAL :num->num)
                                                ((BIT1 :num->num)
                                                 (_0 :num)))) (s :num))))
                                           ((((/\) :bool->bool->bool)
                                             ((((<) :num->num->bool)
                                               ((((*) :num->num->num)
                                                 (q :num)) (x :num)))
                                              ((((*) :num->num->num)
                                                (p :num)) (y :num))))
                                            ((((<=) :num->num->bool)
                                              ((((*) :num->num->num)
                                                (p :num)) (y :num)))
                                             ((((+) :num->num->num)
                                               ((((*) :num->num->num)
                                                 (q :num)) (x :num)))
                                              (r :num)))))))
                                        ((((,) :num->num->num#num)
                                          (x :num)) (y :num))))))))))
                                (NIL :(num#num->bool)list)))))))
                          ((((=) :num->num->bool)
                            ((CARD :(num#num->bool)->num)
                             ((GSPEC :(num#num->bool)->num#num->bool)
                              (\(v :num#num).
                               (((?) :(num->bool)->bool)
                                (\(x :num).
                                 (((?) :(num->bool)->bool)
                                  (\(y :num).
                                   ((((SETSPEC :num#num->bool->num#num->bool)
                                      (v :num#num))
                                     ((((/\) :bool->bool->bool)
                                       ((((IN) :num->(num->bool)->bool)
                                         (x :num))
                                        ((((..) :num->num->num->bool)
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num))))
                                         (r :num))))
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :num->(num->bool)->bool)
                                          (y :num))
                                         ((((..) :num->num->num->bool)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))) (s :num))))
                                       ((((<) :num->num->bool)
                                         ((((+) :num->num->num)
                                           ((((*) :num->num->num)
                                             (q :num)) (x :num)))
                                          (r :num)))
                                        ((((*) :num->num->num)
                                          (p :num)) (y :num))))))
                                    ((((,) :num->num->num#num)
                                      (x :num)) (y :num)))))))))))
                           ((CARD :(num#num->bool)->num)
                            (c :num#num->bool))))))) [106]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "{x,y | x IN 1..r /\\ y IN 1..s /\\ p * y + s < q * x}")),8,13,15,20,23,105;
                      (((?) :((num#num->bool)->bool)->bool)
                       (\(b :num#num->bool).
                        (((?) :((num#num->bool)->bool)->bool)
                         (\(c :num#num->bool).
                          ((((/\) :bool->bool->bool)
                            ((((=) :(num#num->bool)->(num#num->bool)->bool)
                              ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
                                ((GSPEC :(num#num->bool)->num#num->bool)
                                 (\(v :num#num).
                                  (((?) :(num->bool)->bool)
                                   (\(x :num).
                                    (((?) :(num->bool)->bool)
                                     (\(y :num).
                                      ((((SETSPEC :num#num->bool->num#num->bool)
                                         (v :num#num))
                                        ((((/\) :bool->bool->bool)
                                          ((((IN) :num->(num->bool)->bool)
                                            (x :num))
                                           ((((..) :num->num->num->bool)
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num)
                                               (_0 :num)))) (r :num))))
                                         ((((/\) :bool->bool->bool)
                                           ((((IN) :num->(num->bool)->bool)
                                             (y :num))
                                            ((((..) :num->num->num->bool)
                                              ((NUMERAL :num->num)
                                               ((BIT1 :num->num)
                                                (_0 :num)))) (s :num))))
                                          ((((/\) :bool->bool->bool)
                                            ((((<) :num->num->bool)
                                              ((((*) :num->num->num)
                                                (p :num)) (y :num)))
                                             ((((*) :num->num->num)
                                               (q :num)) (x :num))))
                                           ((((<=) :num->num->bool)
                                             ((((*) :num->num->num)
                                               (q :num)) (x :num)))
                                            ((((+) :num->num->num)
                                              ((((*) :num->num->num)
                                                (p :num)) (y :num)))
                                             (s :num)))))))
                                       ((((,) :num->num->num#num)
                                         (x :num)) (y :num))))))))))
                               ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
                                 (b :num#num->bool))
                                ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
                                  (c :num#num->bool))
                                 ((GSPEC :(num#num->bool)->num#num->bool)
                                  (\(v :num#num).
                                   (((?) :(num->bool)->bool)
                                    (\(x :num).
                                     (((?) :(num->bool)->bool)
                                      (\(y :num).
                                       ((((SETSPEC :num#num->bool->num#num->bool)
                                          (v :num#num))
                                         ((((/\) :bool->bool->bool)
                                           ((((IN) :num->(num->bool)->bool)
                                             (x :num))
                                            ((((..) :num->num->num->bool)
                                              ((NUMERAL :num->num)
                                               ((BIT1 :num->num)
                                                (_0 :num)))) (r :num))))
                                          ((((/\) :bool->bool->bool)
                                            ((((IN) :num->(num->bool)->bool)
                                              (y :num))
                                             ((((..) :num->num->num->bool)
                                               ((NUMERAL :num->num)
                                                ((BIT1 :num->num)
                                                 (_0 :num)))) (s :num))))
                                           ((((/\) :bool->bool->bool)
                                             ((((<) :num->num->bool)
                                               ((((*) :num->num->num)
                                                 (q :num)) (x :num)))
                                              ((((*) :num->num->num)
                                                (p :num)) (y :num))))
                                            ((((<=) :num->num->bool)
                                              ((((*) :num->num->num)
                                                (p :num)) (y :num)))
                                             ((((+) :num->num->num)
                                               ((((*) :num->num->num)
                                                 (q :num)) (x :num)))
                                              (r :num)))))))
                                        ((((,) :num->num->num#num)
                                          (x :num)) (y :num)))))))))))))
                             ((((CROSS) :(num->bool)->(num->bool)->num#num->bool)
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (r :num)))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (s :num)))))
                           ((((/\) :bool->bool->bool)
                             (((PAIRWISE :((num#num->bool)->(num#num->bool)->bool)->(num#num->bool)list->bool)
                               (DISJOINT :(num#num->bool)->(num#num->bool)->bool))
                              (((CONS :(num#num->bool)->(num#num->bool)list->(num#num->bool)list)
                                ((GSPEC :(num#num->bool)->num#num->bool)
                                 (\(v :num#num).
                                  (((?) :(num->bool)->bool)
                                   (\(x :num).
                                    (((?) :(num->bool)->bool)
                                     (\(y :num).
                                      ((((SETSPEC :num#num->bool->num#num->bool)
                                         (v :num#num))
                                        ((((/\) :bool->bool->bool)
                                          ((((IN) :num->(num->bool)->bool)
                                            (x :num))
                                           ((((..) :num->num->num->bool)
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num)
                                               (_0 :num)))) (r :num))))
                                         ((((/\) :bool->bool->bool)
                                           ((((IN) :num->(num->bool)->bool)
                                             (y :num))
                                            ((((..) :num->num->num->bool)
                                              ((NUMERAL :num->num)
                                               ((BIT1 :num->num)
                                                (_0 :num)))) (s :num))))
                                          ((((/\) :bool->bool->bool)
                                            ((((<) :num->num->bool)
                                              ((((*) :num->num->num)
                                                (p :num)) (y :num)))
                                             ((((*) :num->num->num)
                                               (q :num)) (x :num))))
                                           ((((<=) :num->num->bool)
                                             ((((*) :num->num->num)
                                               (q :num)) (x :num)))
                                            ((((+) :num->num->num)
                                              ((((*) :num->num->num)
                                                (p :num)) (y :num)))
                                             (s :num)))))))
                                       ((((,) :num->num->num#num)
                                         (x :num)) (y :num))))))))))
                               (((CONS :(num#num->bool)->(num#num->bool)list->(num#num->bool)list)
                                 (b :num#num->bool))
                                (((CONS :(num#num->bool)->(num#num->bool)list->(num#num->bool)list)
                                  (c :num#num->bool))
                                 (((CONS :(num#num->bool)->(num#num->bool)list->(num#num->bool)list)
                                   ((GSPEC :(num#num->bool)->num#num->bool)
                                    (\(v :num#num).
                                     (((?) :(num->bool)->bool)
                                      (\(x :num).
                                       (((?) :(num->bool)->bool)
                                        (\(y :num).
                                         ((((SETSPEC :num#num->bool->num#num->bool)
                                            (v :num#num))
                                           ((((/\) :bool->bool->bool)
                                             ((((IN) :num->(num->bool)->bool)
                                               (x :num))
                                              ((((..) :num->num->num->bool)
                                                ((NUMERAL :num->num)
                                                 ((BIT1 :num->num)
                                                  (_0 :num))))
                                               (r :num))))
                                            ((((/\) :bool->bool->bool)
                                              ((((IN) :num->(num->bool)->bool)
                                                (y :num))
                                               ((((..) :num->num->num->bool)
                                                 ((NUMERAL :num->num)
                                                  ((BIT1 :num->num)
                                                   (_0 :num))))
                                                (s :num))))
                                             ((((/\) :bool->bool->bool)
                                               ((((<) :num->num->bool)
                                                 ((((*) :num->num->num)
                                                   (q :num)) (x :num)))
                                                ((((*) :num->num->num)
                                                  (p :num)) (y :num))))
                                              ((((<=) :num->num->bool)
                                                ((((*) :num->num->num)
                                                  (p :num)) (y :num)))
                                               ((((+) :num->num->num)
                                                 ((((*) :num->num->num)
                                                   (q :num)) (x :num)))
                                                (r :num)))))))
                                          ((((,) :num->num->num#num)
                                            (x :num)) (y :num))))))))))
                                  (NIL :(num#num->bool)list)))))))
                            ((((=) :num->num->bool)
                              ((CARD :(num#num->bool)->num)
                               (b :num#num->bool)))
                             ((CARD :(num#num->bool)->num)
                              (c :num#num->bool))))))))) [107]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "{x,y | x IN 1..r /\\ y IN 1..s /\\ q * x + r < p * y}")),8,13,15,20,23,106;
                      ((EVEN:num->bool)
                       ((CARD:(num#num->bool)->num)
                       {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                          (y:num) IN 1..(s:num) /\
                                          (p:num) * (y:num) <
                                          (q:num) * (x:num) /\
                                          (q:num) * (x:num) <=
                                          (p:num) * (y:num) + (s:num)}) =
                       (EVEN:num->bool)
                       ((CARD:(num#num->bool)->num)
                       {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                          (y:num) IN 1..(s:num) /\
                                          (q:num) * (x:num) <
                                          (p:num) * (y:num) /\
                                          (p:num) * (y:num) <=
                                          (q:num) * (x:num) + (r:num)})) =
                      ~((ODD:num->bool) (r:num) /\
                        (ODD:num->bool) (s:num)) [108]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (exec_tactic "let rlemma =\n  prove\n    ((parse_term\n        \"!a b c d r s.\\n          a UNION b UNION c UNION d = (1..r) CROSS (1..s) /\\\\\\n          PAIRWISE DISJOINT [a;b;c;d] /\\\\ CARD b = CARD c\\n          ==> ((EVEN(CARD a) <=> EVEN(CARD d)) <=> ~(ODD r /\\\\ ODD s))\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (thenl_\n                           (then_\n                              (then_ (REPEAT STRIP_TAC)\n                                 (SUBGOAL_THEN\n                                    (parse_term\n                                       \"CARD(a:num#num->bool) + CARD(b:num#num->bool) +\\n                  CARD(c:num#num->bool) + CARD(d:num#num->bool) = r * s\")\n                                    (fun th ->\n                                       then_\n                                         (then_\n                                            (MP_TAC\n                                               (AP_TERM (parse_term \"EVEN\")\n                                                  th))\n                                            (ASM_REWRITE_TAC\n                                               [EVEN_ADD;\n                                               GSYM NOT_EVEN;\n                                               EVEN_MULT])) (CONV_TAC TAUT))))\n                              (SUBGOAL_THEN\n                                 (parse_term\n                                    \"FINITE(a:num#num->bool) /\\\\ FINITE(b:num#num->bool) /\\\\\\n      FINITE(c:num#num->bool) /\\\\ FINITE(d:num#num->bool)\")\n                                 STRIP_ASSUME_TAC))\n                           [then_ (ASM_REWRITE_TAC [GSYM FINITE_UNION])\n                              (REWRITE_TAC [FINITE_CROSS_EQ; FINITE_NUMSEG]);\n                           ALL_TAC])\n                        (FIRST_X_ASSUM\n                           ((o) MP_TAC\n                              (AP_TERM\n                                 (parse_term \"CARD:(num#num->bool)->num\")))))\n                     (SIMP_TAC [CARD_CROSS; CARD_NUMSEG_1; FINITE_NUMSEG]))\n                  (DISCH_THEN ((o) SUBST1_TAC SYM)))\n               (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [PAIRWISE]))))\n            (REWRITE_TAC [PAIRWISE; DISJOINT; ALL]))\n         (ASM_SIMP_TAC\n            [CARD_UNION;\n            FINITE_UNION;\n            SET_RULE\n              (parse_term\n                 \"a INTER (b UNION c) = {} <=> a INTER b = {} /\\\\ a INTER c = {}\")]))) in\nMATCH_MP_TAC rlemma"),8,13,15,20,23,107;
                      (EVEN:num->bool)
                      ((CARD:(num#num->bool)->num)
                       {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                          (y:num) IN 1..(s:num) /\
                                          (p:num) * (y:num) <
                                          (q:num) * (x:num) /\
                                          (q:num) * (x:num) <=
                                          (p:num) * (y:num) + (s:num)} +
                       (CARD:(num#num->bool)->num)
                       {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                          (y:num) IN 1..(s:num) /\
                                          (q:num) * (x:num) <
                                          (p:num) * (y:num) /\
                                          (p:num) * (y:num) <=
                                          (q:num) * (x:num) + (r:num)}) =
                      ~(ODD:num->bool) ((r:num) * (s:num)) [109]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EVEN_ADD; ODD_MULT]),8,13,15,20,23,108;
                      (EVEN:num->bool)
                      ((CARD:(num#num->bool)->num)
                       {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                          (y:num) IN 1..(s:num) /\
                                          (p:num) * (y:num) <
                                          (q:num) * (x:num) /\
                                          (q:num) * (x:num) <=
                                          (p:num) * (y:num) + (s:num)} +
                       (CARD:(num#num->bool)->num)
                       {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                          (y:num) IN 1..(s:num) /\
                                          (q:num) * (x:num) <
                                          (p:num) * (y:num) /\
                                          (p:num) * (y:num) <=
                                          (q:num) * (x:num) + (r:num)}) =
                      (EVEN:num->bool) ((r:num) * (s:num)) [110]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM NOT_ODD]),8,13,15,20,23,109;
                      (COND:bool->int->int->int)
                      ((EVEN:num->bool)
                      ((CARD:(num#num->bool)->num)
                       {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                          (y:num) IN 1..(s:num) /\
                                          (p:num) * (y:num) <
                                          (q:num) * (x:num) /\
                                          (q:num) * (x:num) <=
                                          (p:num) * (y:num) + (s:num)} +
                       (CARD:(num#num->bool)->num)
                       {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                          (y:num) IN 1..(s:num) /\
                                          (q:num) * (x:num) <
                                          (p:num) * (y:num) /\
                                          (p:num) * (y:num) <=
                                          (q:num) * (x:num) + (r:num)})) =
                      (COND:bool->int->int->int)
                      ((EVEN:num->bool) ((r:num) * (s:num))) [111]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),8,13,15,20,23,110;
                      (COND:bool->int->int->int)
                      ((EVEN:num->bool)
                      ((CARD:(num#num->bool)->num)
                       {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                          (y:num) IN 1..(s:num) /\
                                          (p:num) * (y:num) <
                                          (q:num) * (x:num) /\
                                          (q:num) * (x:num) <=
                                          (p:num) * (y:num) + (s:num)} +
                       (CARD:(num#num->bool)->num)
                       {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                          (y:num) IN 1..(s:num) /\
                                          (q:num) * (x:num) <
                                          (p:num) * (y:num) /\
                                          (p:num) * (y:num) <=
                                          (q:num) * (x:num) + (r:num)}))
                      ((int_of_num:num->int)1) =
                      (COND:bool->int->int->int)
                      ((EVEN:num->bool) ((r:num) * (s:num)))
                      ((int_of_num:num->int)1) [112]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_THM_TAC),8,13,15,20,23,111;
                      (if (EVEN:num->bool)
                          ((CARD:(num#num->bool)->num)
                           {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                              (y:num) IN 1..(s:num) /\
                                              (p:num) * (y:num) <
                                              (q:num) * (x:num) /\
                                              (q:num) * (x:num) <=
                                              (p:num) * (y:num) +
                                              (s:num)} +
                           (CARD:(num#num->bool)->num)
                           {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                              (y:num) IN 1..(s:num) /\
                                              (q:num) * (x:num) <
                                              (p:num) * (y:num) /\
                                              (p:num) * (y:num) <=
                                              (q:num) * (x:num) +
                                              (r:num)})
                       then (int_of_num:num->int)1
                       else (int_neg:int->int) ((int_of_num:num->int)1)) =
                      (if (EVEN:num->bool) ((r:num) * (s:num))
                       then (int_of_num:num->int)1
                       else (int_neg:int->int) ((int_of_num:num->int)1)) [113]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_THM_TAC),8,13,15,20,23,112;
                      (int_pow:int->num->int)
                      ((int_neg:int->int) ((int_of_num:num->int)1))
                      ((CARD:(num#num->bool)->num)
                       {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                          (y:num) IN 1..(s:num) /\
                                          (p:num) * (y:num) <
                                          (q:num) * (x:num) /\
                                          (q:num) * (x:num) <=
                                          (p:num) * (y:num) + (s:num)} +
                       (CARD:(num#num->bool)->num)
                       {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                          (y:num) IN 1..(s:num) /\
                                          (q:num) * (x:num) <
                                          (p:num) * (y:num) /\
                                          (p:num) * (y:num) <=
                                          (q:num) * (x:num) + (r:num)}) =
                      (int_pow:int->num->int)
                      ((int_neg:int->int) ((int_of_num:num->int)1))
                      ((r:num) * (s:num)) [114]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_POW_NEG; INT_POW_ONE]),8,13,15,20,23,113;
                      (int_mul:int->int->int)
                      ((int_pow:int->num->int)
                       ((int_neg:int->int) ((int_of_num:num->int)1))
                      ((CARD:(num#num->bool)->num)
                      {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                         (y:num) IN 1..(s:num) /\
                                         (p:num) * (y:num) <
                                         (q:num) * (x:num) /\
                                         (q:num) * (x:num) <=
                                         (p:num) * (y:num) + (s:num)}))
                      ((int_pow:int->num->int)
                       ((int_neg:int->int) ((int_of_num:num->int)1))
                      ((CARD:(num#num->bool)->num)
                      {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                         (y:num) IN 1..(s:num) /\
                                         (q:num) * (x:num) <
                                         (p:num) * (y:num) /\
                                         (p:num) * (y:num) <=
                                         (q:num) * (x:num) + (r:num)})) =
                      (int_pow:int->num->int)
                      ((int_neg:int->int) ((int_of_num:num->int)1))
                      ((r:num) * (s:num)) [115]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INT_POW_ADD]),8,13,15,20,23,114;
                      (int_mul:int->int->int)
                      ((int_pow:int->num->int)
                       ((int_neg:int->int) ((int_of_num:num->int)1))
                      ((CARD:(num#num->bool)->num)
                      {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                         (y:num) IN 1..(s:num) /\
                                         (p:num) * (y:num) <
                                         (q:num) * (x:num) /\
                                         (q:num) * (x:num) <=
                                         (p:num) * (y:num) + (s:num)}))
                      ((int_pow:int->num->int)
                       ((int_neg:int->int) ((int_of_num:num->int)1))
                      ((CARD:(num#num->bool)->num)
                      {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                         (y:num) IN 1..(s:num) /\
                                         (q:num) * (x:num) <
                                         (p:num) * (y:num) /\
                                         (p:num) * (y:num) <=
                                         (q:num) * (x:num) + (r:num)})) =
                      (int_pow:int->num->int)
                      ((int_neg:int->int) ((int_of_num:num->int)1))
                      (((p:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [116] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(p - 1) DIV 2 = r /\\ (q - 1) DIV 2 = s")
  (CONJUNCTS_THEN SUBST1_TAC)),8,13,15,20,23,25,115;
                      (jacobi:num#num->int) ((p:num),(q:num)) =
                      (int_pow:int->num->int)
                      ((int_neg:int->int) ((int_of_num:num->int)1))
                      ((CARD:(num#num->bool)->num)
                      {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                         (y:num) IN 1..(s:num) /\
                                         (p:num) * (y:num) <
                                         (q:num) * (x:num) /\
                                         (q:num) * (x:num) <=
                                         (p:num) * (y:num) + (s:num)})
                      ==> (jacobi:num#num->int) ((q:num),(p:num)) =
                          (int_pow:int->num->int)
                          ((int_neg:int->int) ((int_of_num:num->int)1))
                          ((CARD:(num#num->bool)->num)
                          {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                             (y:num) IN 1..(s:num) /\
                                             (q:num) * (x:num) <
                                             (p:num) * (y:num) /\
                                             (p:num) * (y:num) <=
                                             (q:num) * (x:num) +
                                             (r:num)})
                      ==> (int_mul:int->int->int)
                          ((jacobi:num#num->int) ((p:num),(q:num)))
                          ((jacobi:num#num->int) ((q:num),(p:num))) =
                          (int_pow:int->num->int)
                          ((int_neg:int->int) ((int_of_num:num->int)1))
                          (((p:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [117]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN SUBST1_TAC)),8,13,15,20,23,116;
                      ((prime:num->bool) (p:num) /\
                       (prime:num->bool) (q:num) /\
                       (num_coprime:num#num->bool) ((p:num),(q:num)) /\
                       2 * (r:num) + 1 = (p:num) /\
                       2 * (s:num) + 1 = (q:num)
                       ==> (jacobi:num#num->int) ((p:num),(q:num)) =
                           (int_pow:int->num->int)
                           ((int_neg:int->int)
                           ((int_of_num:num->int)1))
                           ((CARD:(num#num->bool)->num)
                           {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                              (y:num) IN 1..(s:num) /\
                                              (p:num) * (y:num) <
                                              (q:num) * (x:num) /\
                                              (q:num) * (x:num) <=
                                              (p:num) * (y:num) +
                                              (s:num)}))
                      ==> ((prime:num->bool) (p:num) /\
                           (prime:num->bool) (q:num) /\
                           (num_coprime:num#num->bool)
                           ((p:num),(q:num)) /\
                           2 * (r:num) + 1 = (p:num) /\
                           2 * (s:num) + 1 = (q:num)
                           ==> (jacobi:num#num->int) ((q:num),(p:num)) =
                               (int_pow:int->num->int)
                               ((int_neg:int->int)
                               ((int_of_num:num->int)1))
                               ((CARD:(num#num->bool)->num)
                               {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                                  (y:num) IN 1..(s:num) /\
                                                  (q:num) * (x:num) <
                                                  (p:num) * (y:num) /\
                                                  (p:num) * (y:num) <=
                                                  (q:num) * (x:num) +
                                                  (r:num)}))
                      ==> (int_mul:int->int->int)
                          ((jacobi:num#num->int) ((p:num),(q:num)))
                          ((jacobi:num#num->int) ((q:num),(p:num))) =
                          (int_pow:int->num->int)
                          ((int_neg:int->int) ((int_of_num:num->int)1))
                          (((p:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [118]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,13,15,20,23,117;
                      ((prime:num->bool) (p:num) /\
                       (prime:num->bool) (q:num) /\
                       (num_coprime:num#num->bool) ((p:num),(q:num)) /\
                       2 * (r:num) + 1 = (p:num) /\
                       2 * (s:num) + 1 = (q:num)
                       ==> (jacobi:num#num->int) ((q:num),(p:num)) =
                           (int_pow:int->num->int)
                           ((int_neg:int->int)
                           ((int_of_num:num->int)1))
                           ((CARD:(num#num->bool)->num)
                           {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                              (y:num) IN 1..(s:num) /\
                                              (q:num) * (x:num) <
                                              (p:num) * (y:num) /\
                                              (p:num) * (y:num) <=
                                              (q:num) * (x:num) +
                                              (r:num)}))
                      ==> (int_mul:int->int->int)
                          ((jacobi:num#num->int) ((p:num),(q:num)))
                          ((jacobi:num#num->int) ((q:num),(p:num))) =
                          (int_pow:int->num->int)
                          ((int_neg:int->int) ((int_of_num:num->int)1))
                          (((p:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [119]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (exec_tactic "let flemma =\n  prove\n    ((parse_term \"!r s p. FINITE {x,y | x IN 1..r /\\\\ y IN 1..s /\\\\ p x y}\"),\n      (then_\n         (then_\n            (then_ (then_ (REPEAT GEN_TAC) (MATCH_MP_TAC FINITE_SUBSET))\n               (EXISTS_TAC (parse_term \"(1..r) CROSS (1..s)\")))\n            (REWRITE_TAC [FINITE_CROSS_EQ; FINITE_NUMSEG]))\n         (SIMP_TAC [SUBSET; FORALL_IN_GSPEC; IN_CROSS]))) in\nlet glemma =\n  prove\n    ((parse_term\n        \"!p q r s. prime p /\\\\ prime q /\\\\ coprime(p,q) /\\\\\\n               2 * r + 1 = p /\\\\ 2 * s + 1 = q\\n               ==> jacobi(q,p) =\\n                   -- &1 pow CARD {x,y | x IN 1..r /\\\\ y IN 1..s /\\\\\\n                                         q * x < p * y /\\\\ p * y <= q * x + r}\"),\n      (thenl_\n         (then_\n            (then_\n               (then_\n                  (thenl_\n                     (then_\n                        (thenl_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_ (ONCE_REWRITE_TAC [COPRIME_SYM])\n                                       (REPEAT STRIP_TAC))\n                                    (MP_TAC\n                                       (SPECL\n                                          [parse_term \"q:num\";\n                                          parse_term \"p:num\"]\n                                          JACOBI_GAUSS_LEMMA)))\n                                 (ASM_REWRITE_TAC [])) ANTS_TAC)\n                           [then_\n                              (then_ (EXPAND_TAC \"p\")\n                                 (DISCH_THEN\n                                    ((o) MP_TAC (AP_TERM (parse_term \"EVEN\")))))\n                              (REWRITE_TAC [EVEN_ADD; EVEN_MULT; ARITH]);\n                           then_ (DISCH_THEN SUBST1_TAC) AP_TERM_TAC])\n                        (SUBGOAL_THEN (parse_term \"(p - 1) DIV 2 = r\")\n                           SUBST1_TAC))\n                     [then_ (EXPAND_TAC \"p\") ARITH_TAC; ALL_TAC])\n                  (MATCH_MP_TAC EQ_TRANS))\n               (EXISTS_TAC\n                  (parse_term\n                     \"CARD {x,y | x IN 1..r /\\\\ y IN 1..s /\\\\\\n                  y = (q * x) DIV p + 1 /\\\\ r < (q * x) MOD p}\")))\n            CONJ_TAC)\n         [thenl_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_\n                                       (thenl_\n                                          (then_\n                                             (then_\n                                                (then_\n                                                   (MATCH_MP_TAC\n                                                      CARD_IMAGE_INJ_EQ)\n                                                   (EXISTS_TAC\n                                                      (parse_term\n                                                         \"\\\\(x:num,y:num). x\")))\n                                                (REWRITE_TAC\n                                                   [FORALL_IN_GSPEC;\n                                                   EXISTS_UNIQUE_THM;\n                                                   IN_NUMSEG;\n                                                   flemma;\n                                                   IMP_CONJ;\n                                                   RIGHT_FORALL_IMP_THM;\n                                                   EXISTS_IN_GSPEC]))\n                                             CONJ_TAC) [SET_TAC []; ALL_TAC])\n                                       (X_GEN_TAC (parse_term \"x:num\")))\n                                    DISCH_TAC) DISCH_TAC) DISCH_TAC)\n                           (SIMP_TAC [PAIR_EQ]))\n                        (EXISTS_TAC (parse_term \"x:num\")))\n                     (EXISTS_TAC (parse_term \"(q * x) DIV p + 1\")))\n                  (ASM_REWRITE_TAC [ARITH_RULE (parse_term \"1 <= n + 1\")]))\n               (SUBGOAL_THEN (parse_term \"p * (q * x) DIV p + r < q * r\")\n                  MP_TAC))\n            [then_\n               (then_\n                  (then_\n                     (then_ (MATCH_MP_TAC LTE_TRANS)\n                        (EXISTS_TAC (parse_term \"q * x:num\")))\n                     (ASM_REWRITE_TAC [LE_MULT_LCANCEL]))\n                  (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [MULT_SYM]))\n               (ASM_MESON_TAC [PRIME_IMP_NZ; LT_ADD_LCANCEL; DIVISION]);\n            then_\n              (then_ (MAP_EVERY EXPAND_TAC [\"p\"; \"q\"])\n                 (DISCH_THEN\n                    ((o) MP_TAC\n                       (MATCH_MP\n                          (ARITH_RULE\n                             (parse_term\n                                \"(2 * r + 1) * d + r < (2 * s + 1) * r\\n                      ==> (2 * r) * d < (2 * r) * s\"))))))\n              (SIMP_TAC\n                 [LT_MULT_LCANCEL;\n                 ARITH_RULE (parse_term \"x < y ==> x + 1 <= y\")])];\n         thenl_\n           (then_\n              (then_\n                 (then_\n                    (then_\n                       (then_\n                          (then_ AP_TERM_TAC\n                             (REWRITE_TAC\n                                [EXTENSION;\n                                IN_ELIM_PAIR_THM;\n                                FORALL_PAIR_THM]))\n                          (MAP_EVERY X_GEN_TAC\n                             [parse_term \"x:num\"; parse_term \"y:num\"]))\n                       AP_TERM_TAC) AP_TERM_TAC) EQ_TAC) DISCH_TAC)\n           [then_\n              (then_\n                 (then_\n                    (then_\n                       (MP_TAC\n                          (MATCH_MP PRIME_IMP_NZ\n                             (ASSUME (parse_term \"prime p\"))))\n                       (DISCH_THEN\n                          ((o) ((o) MP_TAC (SPEC (parse_term \"q * x:num\")))\n                             (MATCH_MP DIVISION))))\n                    (FIRST_ASSUM (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)))\n                 (UNDISCH_TAC (parse_term \"2 * r + 1 = p\"))) ARITH_TAC;\n           then_\n             (then_\n                (then_\n                   (thenl_\n                      (then_\n                         (then_\n                            (thenl_\n                               (then_\n                                  (MATCH_MP_TAC\n                                     (TAUT\n                                        (parse_term\n                                           \"a /\\\\ (a ==> b) ==> a /\\\\ b\")))\n                                  CONJ_TAC)\n                               [ALL_TAC;\n                               then_\n                                 (then_\n                                    (then_ (DISCH_THEN SUBST_ALL_TAC)\n                                       (MATCH_MP_TAC\n                                          (ARITH_RULE\n                                             (parse_term\n                                                \"!p d. 2 * r + 1 = p /\\\\ p * (d + 1) <= (d * p + m) + r\\n                  ==> r < m\"))))\n                                    (MAP_EVERY EXISTS_TAC\n                                       [parse_term \"p:num\";\n                                       parse_term \"(q * x) DIV p\"]))\n                                 (ASM_MESON_TAC [DIVISION; PRIME_IMP_NZ])])\n                            (MATCH_MP_TAC\n                               (ARITH_RULE\n                                  (parse_term\n                                     \"~(x <= y) /\\\\ ~(y + 2 <= x) ==> x = y + 1\"))))\n                         (REPEAT STRIP_TAC))\n                      [thenl_\n                         (SUBGOAL_THEN\n                            (parse_term \"y * p <= ((q * x) DIV p) * p\")\n                            MP_TAC)\n                         [ASM_SIMP_TAC [LE_MULT_RCANCEL; PRIME_IMP_NZ];\n                         ALL_TAC];\n                      thenl_\n                        (SUBGOAL_THEN\n                           (parse_term \"((q * x) DIV p + 2) * p <= y * p\")\n                           MP_TAC)\n                        [ASM_SIMP_TAC [LE_MULT_RCANCEL; PRIME_IMP_NZ];\n                        ALL_TAC]])\n                   (MP_TAC\n                      (MATCH_MP PRIME_IMP_NZ (ASSUME (parse_term \"prime p\")))))\n                (DISCH_THEN\n                   ((o) ((o) MP_TAC (SPEC (parse_term \"q * x:num\")))\n                      (MATCH_MP DIVISION)))) ASM_ARITH_TAC]])) in\nlet hlemma =\n  prove\n    ((parse_term\n        \"!p q r s. prime p /\\\\ prime q /\\\\ coprime(p,q) /\\\\\\n               2 * r + 1 = p /\\\\ 2 * s + 1 = q\\n               ==> jacobi(p,q) =\\n                   -- &1 pow CARD {x,y | x IN 1..r /\\\\ y IN 1..s /\\\\\\n                                         p * y < q * x /\\\\ q * x <= p * y + s}\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_ (REPEAT STRIP_TAC)\n                                       (MP_TAC\n                                          (SPECL\n                                             [parse_term \"q:num\";\n                                             parse_term \"p:num\";\n                                             parse_term \"s:num\";\n                                             parse_term \"r:num\"] glemma)))\n                                    (ONCE_REWRITE_TAC [COPRIME_SYM]))\n                                 (ASM_REWRITE_TAC []))\n                              (DISCH_THEN SUBST1_TAC)) AP_TERM_TAC)\n                        (MATCH_MP_TAC CARD_IMAGE_INJ_EQ))\n                     (EXISTS_TAC (parse_term \"\\\\(x:num,y:num). (y,x)\")))\n                  (REWRITE_TAC [flemma]))\n               (REWRITE_TAC\n                  [EXISTS_UNIQUE_THM; FORALL_PAIR_THM; EXISTS_PAIR_THM]))\n            (SIMP_TAC [IN_ELIM_PAIR_THM; PAIR_EQ])) (MESON_TAC []))) in\nMP_TAC\n  (SPECL\n     [parse_term \"p:num\";\n     parse_term \"q:num\";\n     parse_term \"r:num\";\n     parse_term \"s:num\"] hlemma)"),8,13,15,20,23,118;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (exec_tactic "let flemma =\n  prove\n    ((parse_term \"!r s p. FINITE {x,y | x IN 1..r /\\\\ y IN 1..s /\\\\ p x y}\"),\n      (then_\n         (then_\n            (then_ (then_ (REPEAT GEN_TAC) (MATCH_MP_TAC FINITE_SUBSET))\n               (EXISTS_TAC (parse_term \"(1..r) CROSS (1..s)\")))\n            (REWRITE_TAC [FINITE_CROSS_EQ; FINITE_NUMSEG]))\n         (SIMP_TAC [SUBSET; FORALL_IN_GSPEC; IN_CROSS]))) in\nlet glemma =\n  prove\n    ((parse_term\n        \"!p q r s. prime p /\\\\ prime q /\\\\ coprime(p,q) /\\\\\\n               2 * r + 1 = p /\\\\ 2 * s + 1 = q\\n               ==> jacobi(q,p) =\\n                   -- &1 pow CARD {x,y | x IN 1..r /\\\\ y IN 1..s /\\\\\\n                                         q * x < p * y /\\\\ p * y <= q * x + r}\"),\n      (thenl_\n         (then_\n            (then_\n               (then_\n                  (thenl_\n                     (then_\n                        (thenl_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_ (ONCE_REWRITE_TAC [COPRIME_SYM])\n                                       (REPEAT STRIP_TAC))\n                                    (MP_TAC\n                                       (SPECL\n                                          [parse_term \"q:num\";\n                                          parse_term \"p:num\"]\n                                          JACOBI_GAUSS_LEMMA)))\n                                 (ASM_REWRITE_TAC [])) ANTS_TAC)\n                           [then_\n                              (then_ (EXPAND_TAC \"p\")\n                                 (DISCH_THEN\n                                    ((o) MP_TAC (AP_TERM (parse_term \"EVEN\")))))\n                              (REWRITE_TAC [EVEN_ADD; EVEN_MULT; ARITH]);\n                           then_ (DISCH_THEN SUBST1_TAC) AP_TERM_TAC])\n                        (SUBGOAL_THEN (parse_term \"(p - 1) DIV 2 = r\")\n                           SUBST1_TAC))\n                     [then_ (EXPAND_TAC \"p\") ARITH_TAC; ALL_TAC])\n                  (MATCH_MP_TAC EQ_TRANS))\n               (EXISTS_TAC\n                  (parse_term\n                     \"CARD {x,y | x IN 1..r /\\\\ y IN 1..s /\\\\\\n                  y = (q * x) DIV p + 1 /\\\\ r < (q * x) MOD p}\")))\n            CONJ_TAC)\n         [thenl_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_\n                                       (thenl_\n                                          (then_\n                                             (then_\n                                                (then_\n                                                   (MATCH_MP_TAC\n                                                      CARD_IMAGE_INJ_EQ)\n                                                   (EXISTS_TAC\n                                                      (parse_term\n                                                         \"\\\\(x:num,y:num). x\")))\n                                                (REWRITE_TAC\n                                                   [FORALL_IN_GSPEC;\n                                                   EXISTS_UNIQUE_THM;\n                                                   IN_NUMSEG;\n                                                   flemma;\n                                                   IMP_CONJ;\n                                                   RIGHT_FORALL_IMP_THM;\n                                                   EXISTS_IN_GSPEC]))\n                                             CONJ_TAC) [SET_TAC []; ALL_TAC])\n                                       (X_GEN_TAC (parse_term \"x:num\")))\n                                    DISCH_TAC) DISCH_TAC) DISCH_TAC)\n                           (SIMP_TAC [PAIR_EQ]))\n                        (EXISTS_TAC (parse_term \"x:num\")))\n                     (EXISTS_TAC (parse_term \"(q * x) DIV p + 1\")))\n                  (ASM_REWRITE_TAC [ARITH_RULE (parse_term \"1 <= n + 1\")]))\n               (SUBGOAL_THEN (parse_term \"p * (q * x) DIV p + r < q * r\")\n                  MP_TAC))\n            [then_\n               (then_\n                  (then_\n                     (then_ (MATCH_MP_TAC LTE_TRANS)\n                        (EXISTS_TAC (parse_term \"q * x:num\")))\n                     (ASM_REWRITE_TAC [LE_MULT_LCANCEL]))\n                  (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [MULT_SYM]))\n               (ASM_MESON_TAC [PRIME_IMP_NZ; LT_ADD_LCANCEL; DIVISION]);\n            then_\n              (then_ (MAP_EVERY EXPAND_TAC [\"p\"; \"q\"])\n                 (DISCH_THEN\n                    ((o) MP_TAC\n                       (MATCH_MP\n                          (ARITH_RULE\n                             (parse_term\n                                \"(2 * r + 1) * d + r < (2 * s + 1) * r\\n                      ==> (2 * r) * d < (2 * r) * s\"))))))\n              (SIMP_TAC\n                 [LT_MULT_LCANCEL;\n                 ARITH_RULE (parse_term \"x < y ==> x + 1 <= y\")])];\n         thenl_\n           (then_\n              (then_\n                 (then_\n                    (then_\n                       (then_\n                          (then_ AP_TERM_TAC\n                             (REWRITE_TAC\n                                [EXTENSION;\n                                IN_ELIM_PAIR_THM;\n                                FORALL_PAIR_THM]))\n                          (MAP_EVERY X_GEN_TAC\n                             [parse_term \"x:num\"; parse_term \"y:num\"]))\n                       AP_TERM_TAC) AP_TERM_TAC) EQ_TAC) DISCH_TAC)\n           [then_\n              (then_\n                 (then_\n                    (then_\n                       (MP_TAC\n                          (MATCH_MP PRIME_IMP_NZ\n                             (ASSUME (parse_term \"prime p\"))))\n                       (DISCH_THEN\n                          ((o) ((o) MP_TAC (SPEC (parse_term \"q * x:num\")))\n                             (MATCH_MP DIVISION))))\n                    (FIRST_ASSUM (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)))\n                 (UNDISCH_TAC (parse_term \"2 * r + 1 = p\"))) ARITH_TAC;\n           then_\n             (then_\n                (then_\n                   (thenl_\n                      (then_\n                         (then_\n                            (thenl_\n                               (then_\n                                  (MATCH_MP_TAC\n                                     (TAUT\n                                        (parse_term\n                                           \"a /\\\\ (a ==> b) ==> a /\\\\ b\")))\n                                  CONJ_TAC)\n                               [ALL_TAC;\n                               then_\n                                 (then_\n                                    (then_ (DISCH_THEN SUBST_ALL_TAC)\n                                       (MATCH_MP_TAC\n                                          (ARITH_RULE\n                                             (parse_term\n                                                \"!p d. 2 * r + 1 = p /\\\\ p * (d + 1) <= (d * p + m) + r\\n                  ==> r < m\"))))\n                                    (MAP_EVERY EXISTS_TAC\n                                       [parse_term \"p:num\";\n                                       parse_term \"(q * x) DIV p\"]))\n                                 (ASM_MESON_TAC [DIVISION; PRIME_IMP_NZ])])\n                            (MATCH_MP_TAC\n                               (ARITH_RULE\n                                  (parse_term\n                                     \"~(x <= y) /\\\\ ~(y + 2 <= x) ==> x = y + 1\"))))\n                         (REPEAT STRIP_TAC))\n                      [thenl_\n                         (SUBGOAL_THEN\n                            (parse_term \"y * p <= ((q * x) DIV p) * p\")\n                            MP_TAC)\n                         [ASM_SIMP_TAC [LE_MULT_RCANCEL; PRIME_IMP_NZ];\n                         ALL_TAC];\n                      thenl_\n                        (SUBGOAL_THEN\n                           (parse_term \"((q * x) DIV p + 2) * p <= y * p\")\n                           MP_TAC)\n                        [ASM_SIMP_TAC [LE_MULT_RCANCEL; PRIME_IMP_NZ];\n                        ALL_TAC]])\n                   (MP_TAC\n                      (MATCH_MP PRIME_IMP_NZ (ASSUME (parse_term \"prime p\")))))\n                (DISCH_THEN\n                   ((o) ((o) MP_TAC (SPEC (parse_term \"q * x:num\")))\n                      (MATCH_MP DIVISION)))) ASM_ARITH_TAC]])) in\nMP_TAC\n  (SPECL\n     [parse_term \"p:num\";\n     parse_term \"q:num\";\n     parse_term \"r:num\";\n     parse_term \"s:num\"] glemma)"),8,13,15,20,23,119;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC SYM)),8,13,15,20,22;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "s:num")),8,13,15,20,21;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC SYM)),8,13,15,19;
              !(m:num).
                  (p:num) = 2 * (m:num) + 1
                  ==> (!(m:num).
                           (q:num) = 2 * (m:num) + 1
                           ==> (int_mul:int->int->int)
                               ((jacobi:num#num->int)
                               ((p:num),(q:num)))
                               ((jacobi:num#num->int)
                               ((q:num),(p:num))) =
                               (int_pow:int->num->int)
                               ((int_neg:int->int)
                               ((int_of_num:num->int)1))
                               (((p:num) - 1) DIV 2 *
                                ((q:num) - 1) DIV 2)) [120]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "r:num")),8,13,15,18;
              (ODD:num->bool) (p:num)
              ==> (ODD:num->bool) (q:num)
              ==> (int_mul:int->int->int)
                  ((jacobi:num#num->int) ((p:num),(q:num)))
                  ((jacobi:num#num->int) ((q:num),(p:num))) =
                  (int_pow:int->num->int)
                  ((int_neg:int->int) ((int_of_num:num->int)1))
                  (((p:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [121]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ODD_EXISTS; ADD1; LEFT_IMP_EXISTS_THM]),8,13,15,120;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC [parse_term "ODD q"; parse_term "ODD p"]),8,13,17,16,15,121;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),8,13,14;
        qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),8,12;
        !(p':num).
            (prime:num->bool) (p':num)
            ==> (ODD:num->bool) (p:num) /\
                (ODD:num->bool) (p':num) /\
                (num_coprime:num#num->bool) ((p:num),(p':num))
            ==> (int_mul:int->int->int)
                ((jacobi:num#num->int) ((p:num),(p':num)))
                ((jacobi:num#num->int) ((p':num),(p:num))) =
                (int_pow:int->num->int)
                ((int_neg:int->int) ((int_of_num:num->int)1))
                (((p:num) - 1) DIV 2 * ((p':num) - 1) DIV 2) [122]
          by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "q:num")),8,11;
        !(m:num) (n:num).
            ((ODD:num->bool) (p:num) /\
             (ODD:num->bool) (m:num) /\
             (num_coprime:num#num->bool) ((p:num),(m:num))
             ==> (int_mul:int->int->int)
                 ((jacobi:num#num->int) ((p:num),(m:num)))
                 ((jacobi:num#num->int) ((m:num),(p:num))) =
                 (int_pow:int->num->int)
                 ((int_neg:int->int) ((int_of_num:num->int)1))
                 (((p:num) - 1) DIV 2 * ((m:num) - 1) DIV 2)) /\
            ((ODD:num->bool) (p:num) /\
             (ODD:num->bool) (n:num) /\
             (num_coprime:num#num->bool) ((p:num),(n:num))
             ==> (int_mul:int->int->int)
                 ((jacobi:num#num->int) ((p:num),(n:num)))
                 ((jacobi:num#num->int) ((n:num),(p:num))) =
                 (int_pow:int->num->int)
                 ((int_neg:int->int) ((int_of_num:num->int)1))
                 (((p:num) - 1) DIV 2 * ((n:num) - 1) DIV 2))
            ==> (ODD:num->bool) (p:num) /\
                (ODD:num->bool) ((m:num) * (n:num)) /\
                (num_coprime:num#num->bool) ((p:num),(m:num) * (n:num))
            ==> (int_mul:int->int->int)
                ((jacobi:num#num->int) ((p:num),(m:num) * (n:num)))
                ((jacobi:num#num->int) ((m:num) * (n:num),(p:num))) =
                (int_pow:int->num->int)
                ((int_neg:int->int) ((int_of_num:num->int)1))
                (((p:num) - 1) DIV 2 * ((m:num) * (n:num) - 1) DIV 2) [123]
        proof
          let m n be num;
          (num_coprime:num#num->bool) ((p:num),(n:num))
          ==> (num_coprime:num#num->bool) ((p:num),(m:num))
          ==> (ODD:num->bool) (n:num)
          ==> (ODD:num->bool) (m:num)
          ==> (ODD:num->bool) (p:num)
          ==> (int_mul:int->int->int)
              ((int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
              (((p:num) - 1) DIV 2 * ((m:num) - 1) DIV 2))
              ((int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
              (((p:num) - 1) DIV 2 * ((n:num) - 1) DIV 2)) =
              (int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
              (((p:num) - 1) DIV 2 * ((m:num) * (n:num) - 1) DIV 2) [124]
          proof
            assume (num_coprime:num#num->bool) ((p:num),(n:num)) [125];
            assume (num_coprime:num#num->bool) ((p:num),(m:num)) [126];
            assume (ODD:num->bool) (n:num) [127];
            assume (ODD:num->bool) (m:num) [128];
            assume (ODD:num->bool) (p:num) [129];
            (EVEN:num->bool)
            (((m:num) - 1) DIV 2 + ((n:num) - 1) DIV 2) =
            (EVEN:num->bool) (((m:num) * (n:num) - 1) DIV 2) [130]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (exec_tactic "let lemma0 =\n  prove\n    ((parse_term \"!n. ODD n ==> 2 divides (n - 1)\"),\n      (SIMP_TAC [DIVIDES_2; EVEN_SUB; GSYM NOT_EVEN; ARITH])) in\nlet lemma1 =\n  prove\n    ((parse_term\n        \"!m n. ODD m /\\\\ ODD n\\n           ==> (EVEN((m * n - 1) DIV 2) <=>\\n                EVEN((m - 1) DIV 2 + (n - 1) DIV 2))\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_ (REPEAT STRIP_TAC)\n                              (ASM_SIMP_TAC [GSYM DIV_ADD; DIVIDES_2; lemma0]))\n                           (ASM_SIMP_TAC\n                              [DIVIDES_DIVIDES_DIV;\n                              GSYM DIVIDES_2;\n                              ODD_MULT;\n                              DIVIDES_ADD;\n                              lemma0]))\n                        (MATCH_MP_TAC\n                           (NUMBER_RULE\n                              (parse_term\n                                 \"d divides a * b /\\\\ a * b + a + b = c\\n      ==> (d divides c <=> d divides (a + b))\"))))\n                     (ASM_SIMP_TAC [DIVIDES_MUL2; lemma0]))\n                  (REPEAT\n                     (FIRST_X_ASSUM\n                        ((o) MP_TAC (GEN_REWRITE_RULE I [ODD_EXISTS])))))\n               (REPEAT STRIP_TAC))\n            (ASM_REWRITE_TAC [SUC_SUB1; MULT_CLAUSES; ADD_CLAUSES]))\n         ARITH_TAC)) in\nASM_SIMP_TAC [lemma1]"),8,129,128,127,126,125;
            (COND:bool->int->int->int)
            ((EVEN:num->bool)
            (((m:num) - 1) DIV 2 + ((n:num) - 1) DIV 2)) =
            (COND:bool->int->int->int)
            ((EVEN:num->bool) (((m:num) * (n:num) - 1) DIV 2)) [131]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),8,129,128,127,126,125,130;
            (COND:bool->int->int->int)
            ((EVEN:num->bool)
            (((m:num) - 1) DIV 2 + ((n:num) - 1) DIV 2))
            ((int_of_num:num->int)1) =
            (COND:bool->int->int->int)
            ((EVEN:num->bool) (((m:num) * (n:num) - 1) DIV 2))
            ((int_of_num:num->int)1) [132]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),8,129,128,127,126,125,131;
            (if (EVEN:num->bool)
                (((m:num) - 1) DIV 2 + ((n:num) - 1) DIV 2)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1)) =
            (if (EVEN:num->bool) (((m:num) * (n:num) - 1) DIV 2)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1)) [133]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),8,129,128,127,126,125,132;
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            (((m:num) - 1) DIV 2 + ((n:num) - 1) DIV 2) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            (((m:num) * (n:num) - 1) DIV 2) [134]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_POW_NEG; INT_POW_ONE]),8,129,128,127,126,125,133;
            (int_mul:int->int->int)
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            (((m:num) - 1) DIV 2))
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            (((n:num) - 1) DIV 2)) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            (((m:num) * (n:num) - 1) DIV 2) [135]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INT_POW_ADD]),8,129,128,127,126,125,134;
            (int_pow:int->num->int)
            ((int_mul:int->int->int)
             ((int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
             (((m:num) - 1) DIV 2))
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            (((n:num) - 1) DIV 2))) =
            (int_pow:int->num->int)
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            (((m:num) * (n:num) - 1) DIV 2)) [136]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),8,129,128,127,126,125,135;
            (int_pow:int->num->int)
            ((int_mul:int->int->int)
             ((int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
             (((m:num) - 1) DIV 2))
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            (((n:num) - 1) DIV 2)))
            (((p:num) - 1) DIV 2) =
            (int_pow:int->num->int)
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            (((m:num) * (n:num) - 1) DIV 2))
            (((p:num) - 1) DIV 2) [137]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),8,129,128,127,126,125,136;
            (int_mul:int->int->int)
            ((int_pow:int->num->int)
             ((int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
             (((m:num) - 1) DIV 2))
            (((p:num) - 1) DIV 2))
            ((int_pow:int->num->int)
             ((int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
             (((n:num) - 1) DIV 2))
            (((p:num) - 1) DIV 2)) =
            (int_pow:int->num->int)
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            (((m:num) * (n:num) - 1) DIV 2))
            (((p:num) - 1) DIV 2) [138]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INT_POW_MUL]),8,129,128,127,126,125,137;
            (int_mul:int->int->int)
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            (((m:num) - 1) DIV 2 * ((p:num) - 1) DIV 2))
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            (((n:num) - 1) DIV 2 * ((p:num) - 1) DIV 2)) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            (((m:num) * (n:num) - 1) DIV 2 * ((p:num) - 1) DIV 2) [139]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INT_POW_POW]),8,129,128,127,126,125,138;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),8,129,128,127,126,125,139;
          (ODD:num->bool) (p:num) /\
          ((ODD:num->bool) (m:num) /\ (ODD:num->bool) (n:num)) /\
          (num_coprime:num#num->bool) ((p:num),(m:num)) /\
          (num_coprime:num#num->bool) ((p:num),(n:num))
          ==> (int_mul:int->int->int)
              ((int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
              (((p:num) - 1) DIV 2 * ((m:num) - 1) DIV 2))
              ((int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
              (((p:num) - 1) DIV 2 * ((n:num) - 1) DIV 2)) =
              (int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
              (((p:num) - 1) DIV 2 * ((m:num) * (n:num) - 1) DIV 2) [140]
            by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),8,124;
          ((ODD:num->bool) (p:num) /\
           (ODD:num->bool) (m:num) /\
           (num_coprime:num#num->bool) ((p:num),(m:num))
           ==> (int_mul:int->int->int)
               ((jacobi:num#num->int) ((p:num),(m:num)))
               ((jacobi:num#num->int) ((m:num),(p:num))) =
               (int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
               (((p:num) - 1) DIV 2 * ((m:num) - 1) DIV 2)) /\
          ((ODD:num->bool) (p:num) /\
           (ODD:num->bool) (n:num) /\
           (num_coprime:num#num->bool) ((p:num),(n:num))
           ==> (int_mul:int->int->int)
               ((jacobi:num#num->int) ((p:num),(n:num)))
               ((jacobi:num#num->int) ((n:num),(p:num))) =
               (int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
               (((p:num) - 1) DIV 2 * ((n:num) - 1) DIV 2))
          ==> (ODD:num->bool) (p:num) /\
              ((ODD:num->bool) (m:num) /\ (ODD:num->bool) (n:num)) /\
              (num_coprime:num#num->bool) ((p:num),(m:num)) /\
              (num_coprime:num#num->bool) ((p:num),(n:num))
          ==> (int_mul:int->int->int)
              ((int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
              (((p:num) - 1) DIV 2 * ((m:num) - 1) DIV 2))
              ((int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
              (((p:num) - 1) DIV 2 * ((n:num) - 1) DIV 2)) =
              (int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
              (((p:num) - 1) DIV 2 * ((m:num) * (n:num) - 1) DIV 2) [141]
            by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (K ALL_TAC)),8,140;
          ((ODD:num->bool) (p:num) /\
           (ODD:num->bool) (m:num) /\
           (num_coprime:num#num->bool) ((p:num),(m:num))
           ==> (int_mul:int->int->int)
               ((jacobi:num#num->int) ((p:num),(m:num)))
               ((jacobi:num#num->int) ((m:num),(p:num))) =
               (int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
               (((p:num) - 1) DIV 2 * ((m:num) - 1) DIV 2)) /\
          ((ODD:num->bool) (p:num) /\
           (ODD:num->bool) (n:num) /\
           (num_coprime:num#num->bool) ((p:num),(n:num))
           ==> (int_mul:int->int->int)
               ((jacobi:num#num->int) ((p:num),(n:num)))
               ((jacobi:num#num->int) ((n:num),(p:num))) =
               (int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
               (((p:num) - 1) DIV 2 * ((n:num) - 1) DIV 2))
          ==> (ODD:num->bool) (p:num) /\
              ((ODD:num->bool) (m:num) /\ (ODD:num->bool) (n:num)) /\
              (num_coprime:num#num->bool) ((p:num),(m:num)) /\
              (num_coprime:num#num->bool) ((p:num),(n:num))
          ==> (int_mul:int->int->int)
              ((int_mul:int->int->int)
               ((jacobi:num#num->int) ((p:num),(m:num)))
              ((jacobi:num#num->int) ((m:num),(p:num))))
              ((int_mul:int->int->int)
               ((jacobi:num#num->int) ((p:num),(n:num)))
              ((jacobi:num#num->int) ((n:num),(p:num)))) =
              (int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
              (((p:num) - 1) DIV 2 * ((m:num) * (n:num) - 1) DIV 2) [142]
            by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC []),8,141;
          ((ODD:num->bool) (p:num) /\
           (ODD:num->bool) (m:num) /\
           (num_coprime:num#num->bool) ((p:num),(m:num))
           ==> (int_mul:int->int->int)
               ((jacobi:num#num->int) ((p:num),(m:num)))
               ((jacobi:num#num->int) ((m:num),(p:num))) =
               (int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
               (((p:num) - 1) DIV 2 * ((m:num) - 1) DIV 2)) /\
          ((ODD:num->bool) (p:num) /\
           (ODD:num->bool) (n:num) /\
           (num_coprime:num#num->bool) ((p:num),(n:num))
           ==> (int_mul:int->int->int)
               ((jacobi:num#num->int) ((p:num),(n:num)))
               ((jacobi:num#num->int) ((n:num),(p:num))) =
               (int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
               (((p:num) - 1) DIV 2 * ((n:num) - 1) DIV 2))
          ==> (ODD:num->bool) (p:num) /\
              ((ODD:num->bool) (m:num) /\ (ODD:num->bool) (n:num)) /\
              (num_coprime:num#num->bool) ((p:num),(m:num)) /\
              (num_coprime:num#num->bool) ((p:num),(n:num))
          ==> (int_mul:int->int->int)
              ((int_mul:int->int->int)
               ((jacobi:num#num->int) ((p:num),(m:num)))
              ((jacobi:num#num->int) ((p:num),(n:num))))
              ((int_mul:int->int->int)
               ((jacobi:num#num->int) ((m:num),(p:num)))
              ((jacobi:num#num->int) ((n:num),(p:num)))) =
              (int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
              (((p:num) - 1) DIV 2 * ((m:num) * (n:num) - 1) DIV 2) [143]
            by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [INT_ARITH (parse_term "(a * b) * (c * d):int = (a * c) * (b * d)")]),8,142;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [COPRIME_LMUL; COPRIME_RMUL; ODD_MULT; JACOBI_LMUL; JACOBI_RMUL]),8,143;
        ((ODD:num->bool) (p:num) /\
         (num_coprime:num#num->bool) ((p:num),1)
         ==> (int_mul:int->int->int)
             ((jacobi:num#num->int) ((p:num),1))
             ((jacobi:num#num->int) (1,(p:num))) =
             (int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
             (((p:num) - 1) DIV 2 * 0)) /\
        (!(p':num).
             (prime:num->bool) (p':num)
             ==> (ODD:num->bool) (p:num) /\
                 (ODD:num->bool) (p':num) /\
                 (num_coprime:num#num->bool) ((p:num),(p':num))
             ==> (int_mul:int->int->int)
                 ((jacobi:num#num->int) ((p:num),(p':num)))
                 ((jacobi:num#num->int) ((p':num),(p:num))) =
                 (int_pow:int->num->int)
                 ((int_neg:int->int) ((int_of_num:num->int)1))
                 (((p:num) - 1) DIV 2 * ((p':num) - 1) DIV 2)) /\
        (!(m:num) (n:num).
             ((ODD:num->bool) (p:num) /\
              (ODD:num->bool) (m:num) /\
              (num_coprime:num#num->bool) ((p:num),(m:num))
              ==> (int_mul:int->int->int)
                  ((jacobi:num#num->int) ((p:num),(m:num)))
                  ((jacobi:num#num->int) ((m:num),(p:num))) =
                  (int_pow:int->num->int)
                  ((int_neg:int->int) ((int_of_num:num->int)1))
                  (((p:num) - 1) DIV 2 * ((m:num) - 1) DIV 2)) /\
             ((ODD:num->bool) (p:num) /\
              (ODD:num->bool) (n:num) /\
              (num_coprime:num#num->bool) ((p:num),(n:num))
              ==> (int_mul:int->int->int)
                  ((jacobi:num#num->int) ((p:num),(n:num)))
                  ((jacobi:num#num->int) ((n:num),(p:num))) =
                  (int_pow:int->num->int)
                  ((int_neg:int->int) ((int_of_num:num->int)1))
                  (((p:num) - 1) DIV 2 * ((n:num) - 1) DIV 2))
             ==> (ODD:num->bool) (p:num) /\
                 (ODD:num->bool) ((m:num) * (n:num)) /\
                 (num_coprime:num#num->bool)
                 ((p:num),(m:num) * (n:num))
             ==> (int_mul:int->int->int)
                 ((jacobi:num#num->int) ((p:num),(m:num) * (n:num)))
                 ((jacobi:num#num->int) ((m:num) * (n:num),(p:num))) =
                 (int_pow:int->num->int)
                 ((int_neg:int->int) ((int_of_num:num->int)1))
                 (((p:num) - 1) DIV 2 * ((m:num) * (n:num) - 1) DIV 2)) [144]
          by MIZ3_HOL_BRANCHES [""] 3 (REPEAT CONJ_TAC),8,10,122,123;
        ((ODD:num->bool) (p:num) /\
         (ODD:num->bool) 0 /\
         (num_coprime:num#num->bool) ((p:num),0)
         ==> (int_mul:int->int->int)
             ((jacobi:num#num->int) ((p:num),0))
             ((jacobi:num#num->int) (0,(p:num))) =
             (int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
             (((p:num) - 1) DIV 2 * (0 - 1) DIV 2)) /\
        ((ODD:num->bool) (p:num) /\
         (ODD:num->bool) 1 /\
         (num_coprime:num#num->bool) ((p:num),1)
         ==> (int_mul:int->int->int)
             ((jacobi:num#num->int) ((p:num),1))
             ((jacobi:num#num->int) (1,(p:num))) =
             (int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
             (((p:num) - 1) DIV 2 * (1 - 1) DIV 2)) /\
        (!(p':num).
             (prime:num->bool) (p':num)
             ==> (ODD:num->bool) (p:num) /\
                 (ODD:num->bool) (p':num) /\
                 (num_coprime:num#num->bool) ((p:num),(p':num))
             ==> (int_mul:int->int->int)
                 ((jacobi:num#num->int) ((p:num),(p':num)))
                 ((jacobi:num#num->int) ((p':num),(p:num))) =
                 (int_pow:int->num->int)
                 ((int_neg:int->int) ((int_of_num:num->int)1))
                 (((p:num) - 1) DIV 2 * ((p':num) - 1) DIV 2)) /\
        (!(m:num) (n:num).
             ((ODD:num->bool) (p:num) /\
              (ODD:num->bool) (m:num) /\
              (num_coprime:num#num->bool) ((p:num),(m:num))
              ==> (int_mul:int->int->int)
                  ((jacobi:num#num->int) ((p:num),(m:num)))
                  ((jacobi:num#num->int) ((m:num),(p:num))) =
                  (int_pow:int->num->int)
                  ((int_neg:int->int) ((int_of_num:num->int)1))
                  (((p:num) - 1) DIV 2 * ((m:num) - 1) DIV 2)) /\
             ((ODD:num->bool) (p:num) /\
              (ODD:num->bool) (n:num) /\
              (num_coprime:num#num->bool) ((p:num),(n:num))
              ==> (int_mul:int->int->int)
                  ((jacobi:num#num->int) ((p:num),(n:num)))
                  ((jacobi:num#num->int) ((n:num),(p:num))) =
                  (int_pow:int->num->int)
                  ((int_neg:int->int) ((int_of_num:num->int)1))
                  (((p:num) - 1) DIV 2 * ((n:num) - 1) DIV 2))
             ==> (ODD:num->bool) (p:num) /\
                 (ODD:num->bool) ((m:num) * (n:num)) /\
                 (num_coprime:num#num->bool)
                 ((p:num),(m:num) * (n:num))
             ==> (int_mul:int->int->int)
                 ((jacobi:num#num->int) ((p:num),(m:num) * (n:num)))
                 ((jacobi:num#num->int) ((m:num) * (n:num),(p:num))) =
                 (int_pow:int->num->int)
                 ((int_neg:int->int) ((int_of_num:num->int)1))
                 (((p:num) - 1) DIV 2 * ((m:num) * (n:num) - 1) DIV 2)) [145]
          by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),8,144;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC COMPLETE_FACTOR_INDUCT),8,145;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),7;
    !(m:num) (n:num).
        (!(n:num).
             (ODD:num->bool) (m:num) /\
             (ODD:num->bool) (n:num) /\
             (num_coprime:num#num->bool) ((m:num),(n:num))
             ==> (int_mul:int->int->int)
                 ((jacobi:num#num->int) ((m:num),(n:num)))
                 ((jacobi:num#num->int) ((n:num),(m:num))) =
                 (int_pow:int->num->int)
                 ((int_neg:int->int) ((int_of_num:num->int)1))
                 (((m:num) - 1) DIV 2 * ((n:num) - 1) DIV 2)) /\
        (!(n':num).
             (ODD:num->bool) (n:num) /\
             (ODD:num->bool) (n':num) /\
             (num_coprime:num#num->bool) ((n:num),(n':num))
             ==> (int_mul:int->int->int)
                 ((jacobi:num#num->int) ((n:num),(n':num)))
                 ((jacobi:num#num->int) ((n':num),(n:num))) =
                 (int_pow:int->num->int)
                 ((int_neg:int->int) ((int_of_num:num->int)1))
                 (((n:num) - 1) DIV 2 * ((n':num) - 1) DIV 2))
        ==> (!(n':num).
                 (ODD:num->bool) ((m:num) * (n:num)) /\
                 (ODD:num->bool) (n':num) /\
                 (num_coprime:num#num->bool)
                 ((m:num) * (n:num),(n':num))
                 ==> (int_mul:int->int->int)
                     ((jacobi:num#num->int)
                     ((m:num) * (n:num),(n':num)))
                     ((jacobi:num#num->int)
                     ((n':num),(m:num) * (n:num))) =
                     (int_pow:int->num->int)
                     ((int_neg:int->int) ((int_of_num:num->int)1))
                     (((m:num) * (n:num) - 1) DIV 2 *
                      ((n':num) - 1) DIV 2)) [146]
    proof
      let m n be num;
      !(q:num).
          ((ODD:num->bool) (m:num) /\ (ODD:num->bool) (n:num)) /\
          (ODD:num->bool) (q:num) /\
          (num_coprime:num#num->bool) ((m:num),(q:num)) /\
          (num_coprime:num#num->bool) ((n:num),(q:num))
          ==> (int_mul:int->int->int)
              ((int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
              (((m:num) - 1) DIV 2 * ((q:num) - 1) DIV 2))
              ((int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
              (((n:num) - 1) DIV 2 * ((q:num) - 1) DIV 2)) =
              (int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
              (((m:num) * (n:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [147]
      proof
        let q be num;
        (num_coprime:num#num->bool) ((n:num),(q:num))
        ==> (num_coprime:num#num->bool) ((m:num),(q:num))
        ==> (ODD:num->bool) (q:num)
        ==> (ODD:num->bool) (n:num)
        ==> (ODD:num->bool) (m:num)
        ==> (int_mul:int->int->int)
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            (((m:num) - 1) DIV 2 * ((q:num) - 1) DIV 2))
            ((int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
            (((n:num) - 1) DIV 2 * ((q:num) - 1) DIV 2)) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            (((m:num) * (n:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [148]
        proof
          assume (num_coprime:num#num->bool) ((n:num),(q:num)) [149];
          assume (num_coprime:num#num->bool) ((m:num),(q:num)) [150];
          assume (ODD:num->bool) (q:num) [151];
          assume (ODD:num->bool) (n:num) [152];
          assume (ODD:num->bool) (m:num) [153];
          (EVEN:num->bool) (((m:num) - 1) DIV 2 + ((n:num) - 1) DIV 2) =
          (EVEN:num->bool) (((m:num) * (n:num) - 1) DIV 2) [154]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (exec_tactic "let lemma0 =\n  prove\n    ((parse_term \"!n. ODD n ==> 2 divides (n - 1)\"),\n      (SIMP_TAC [DIVIDES_2; EVEN_SUB; GSYM NOT_EVEN; ARITH])) in\nlet lemma1 =\n  prove\n    ((parse_term\n        \"!m n. ODD m /\\\\ ODD n\\n           ==> (EVEN((m * n - 1) DIV 2) <=>\\n                EVEN((m - 1) DIV 2 + (n - 1) DIV 2))\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_ (REPEAT STRIP_TAC)\n                              (ASM_SIMP_TAC [GSYM DIV_ADD; DIVIDES_2; lemma0]))\n                           (ASM_SIMP_TAC\n                              [DIVIDES_DIVIDES_DIV;\n                              GSYM DIVIDES_2;\n                              ODD_MULT;\n                              DIVIDES_ADD;\n                              lemma0]))\n                        (MATCH_MP_TAC\n                           (NUMBER_RULE\n                              (parse_term\n                                 \"d divides a * b /\\\\ a * b + a + b = c\\n      ==> (d divides c <=> d divides (a + b))\"))))\n                     (ASM_SIMP_TAC [DIVIDES_MUL2; lemma0]))\n                  (REPEAT\n                     (FIRST_X_ASSUM\n                        ((o) MP_TAC (GEN_REWRITE_RULE I [ODD_EXISTS])))))\n               (REPEAT STRIP_TAC))\n            (ASM_REWRITE_TAC [SUC_SUB1; MULT_CLAUSES; ADD_CLAUSES]))\n         ARITH_TAC)) in\nASM_SIMP_TAC [lemma1]"),153,152,151,150,149;
          (COND:bool->int->int->int)
          ((EVEN:num->bool)
          (((m:num) - 1) DIV 2 + ((n:num) - 1) DIV 2)) =
          (COND:bool->int->int->int)
          ((EVEN:num->bool) (((m:num) * (n:num) - 1) DIV 2)) [155]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),153,152,151,150,149,154;
          (COND:bool->int->int->int)
          ((EVEN:num->bool)
          (((m:num) - 1) DIV 2 + ((n:num) - 1) DIV 2))
          ((int_of_num:num->int)1) =
          (COND:bool->int->int->int)
          ((EVEN:num->bool) (((m:num) * (n:num) - 1) DIV 2))
          ((int_of_num:num->int)1) [156]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_THM_TAC),153,152,151,150,149,155;
          (if (EVEN:num->bool)
              (((m:num) - 1) DIV 2 + ((n:num) - 1) DIV 2)
           then (int_of_num:num->int)1
           else (int_neg:int->int) ((int_of_num:num->int)1)) =
          (if (EVEN:num->bool) (((m:num) * (n:num) - 1) DIV 2)
           then (int_of_num:num->int)1
           else (int_neg:int->int) ((int_of_num:num->int)1)) [157]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_THM_TAC),153,152,151,150,149,156;
          (int_pow:int->num->int)
          ((int_neg:int->int) ((int_of_num:num->int)1))
          (((m:num) - 1) DIV 2 + ((n:num) - 1) DIV 2) =
          (int_pow:int->num->int)
          ((int_neg:int->int) ((int_of_num:num->int)1))
          (((m:num) * (n:num) - 1) DIV 2) [158]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_POW_NEG; INT_POW_ONE]),153,152,151,150,149,157;
          (int_mul:int->int->int)
          ((int_pow:int->num->int)
           ((int_neg:int->int) ((int_of_num:num->int)1))
          (((m:num) - 1) DIV 2))
          ((int_pow:int->num->int)
           ((int_neg:int->int) ((int_of_num:num->int)1))
          (((n:num) - 1) DIV 2)) =
          (int_pow:int->num->int)
          ((int_neg:int->int) ((int_of_num:num->int)1))
          (((m:num) * (n:num) - 1) DIV 2) [159]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INT_POW_ADD]),153,152,151,150,149,158;
          (int_pow:int->num->int)
          ((int_mul:int->int->int)
           ((int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
           (((m:num) - 1) DIV 2))
          ((int_pow:int->num->int)
           ((int_neg:int->int) ((int_of_num:num->int)1))
          (((n:num) - 1) DIV 2))) =
          (int_pow:int->num->int)
          ((int_pow:int->num->int)
           ((int_neg:int->int) ((int_of_num:num->int)1))
          (((m:num) * (n:num) - 1) DIV 2)) [160]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),153,152,151,150,149,159;
          (int_pow:int->num->int)
          ((int_mul:int->int->int)
           ((int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
           (((m:num) - 1) DIV 2))
          ((int_pow:int->num->int)
           ((int_neg:int->int) ((int_of_num:num->int)1))
          (((n:num) - 1) DIV 2)))
          (((q:num) - 1) DIV 2) =
          (int_pow:int->num->int)
          ((int_pow:int->num->int)
           ((int_neg:int->int) ((int_of_num:num->int)1))
          (((m:num) * (n:num) - 1) DIV 2))
          (((q:num) - 1) DIV 2) [161]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_THM_TAC),153,152,151,150,149,160;
          (int_mul:int->int->int)
          ((int_pow:int->num->int)
           ((int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
           (((m:num) - 1) DIV 2))
          (((q:num) - 1) DIV 2))
          ((int_pow:int->num->int)
           ((int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
           (((n:num) - 1) DIV 2))
          (((q:num) - 1) DIV 2)) =
          (int_pow:int->num->int)
          ((int_pow:int->num->int)
           ((int_neg:int->int) ((int_of_num:num->int)1))
          (((m:num) * (n:num) - 1) DIV 2))
          (((q:num) - 1) DIV 2) [162]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INT_POW_MUL]),153,152,151,150,149,161;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INT_POW_POW]),153,152,151,150,149,162;
      qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),148;
      !(n':num).
          ((ODD:num->bool) (m:num) /\ (ODD:num->bool) (n:num)) /\
          (ODD:num->bool) (n':num) /\
          (num_coprime:num#num->bool) ((m:num),(n':num)) /\
          (num_coprime:num#num->bool) ((n:num),(n':num))
          ==> (int_mul:int->int->int)
              ((int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
              (((m:num) - 1) DIV 2 * ((n':num) - 1) DIV 2))
              ((int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
              (((n:num) - 1) DIV 2 * ((n':num) - 1) DIV 2)) =
              (int_pow:int->num->int)
              ((int_neg:int->int) ((int_of_num:num->int)1))
              (((m:num) * (n:num) - 1) DIV 2 * ((n':num) - 1) DIV 2) [163]
        by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "q:num")),147;
      (!(n:num).
           (ODD:num->bool) (m:num) /\
           (ODD:num->bool) (n:num) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (int_mul:int->int->int)
               ((jacobi:num#num->int) ((m:num),(n:num)))
               ((jacobi:num#num->int) ((n:num),(m:num))) =
               (int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
               (((m:num) - 1) DIV 2 * ((n:num) - 1) DIV 2)) /\
      (!(n':num).
           (ODD:num->bool) (n:num) /\
           (ODD:num->bool) (n':num) /\
           (num_coprime:num#num->bool) ((n:num),(n':num))
           ==> (int_mul:int->int->int)
               ((jacobi:num#num->int) ((n:num),(n':num)))
               ((jacobi:num#num->int) ((n':num),(n:num))) =
               (int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
               (((n:num) - 1) DIV 2 * ((n':num) - 1) DIV 2))
      ==> (!(n':num).
               ((ODD:num->bool) (m:num) /\ (ODD:num->bool) (n:num)) /\
               (ODD:num->bool) (n':num) /\
               (num_coprime:num#num->bool) ((m:num),(n':num)) /\
               (num_coprime:num#num->bool) ((n:num),(n':num))
               ==> (int_mul:int->int->int)
                   ((int_pow:int->num->int)
                    ((int_neg:int->int) ((int_of_num:num->int)1))
                   (((m:num) - 1) DIV 2 * ((n':num) - 1) DIV 2))
                   ((int_pow:int->num->int)
                    ((int_neg:int->int) ((int_of_num:num->int)1))
                   (((n:num) - 1) DIV 2 * ((n':num) - 1) DIV 2)) =
                   (int_pow:int->num->int)
                   ((int_neg:int->int) ((int_of_num:num->int)1))
                   (((m:num) * (n:num) - 1) DIV 2 *
                    ((n':num) - 1) DIV 2)) [164]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),163;
      (!(n:num).
           (ODD:num->bool) (m:num) /\
           (ODD:num->bool) (n:num) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (int_mul:int->int->int)
               ((jacobi:num#num->int) ((m:num),(n:num)))
               ((jacobi:num#num->int) ((n:num),(m:num))) =
               (int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
               (((m:num) - 1) DIV 2 * ((n:num) - 1) DIV 2)) /\
      (!(n':num).
           (ODD:num->bool) (n:num) /\
           (ODD:num->bool) (n':num) /\
           (num_coprime:num#num->bool) ((n:num),(n':num))
           ==> (int_mul:int->int->int)
               ((jacobi:num#num->int) ((n:num),(n':num)))
               ((jacobi:num#num->int) ((n':num),(n:num))) =
               (int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
               (((n:num) - 1) DIV 2 * ((n':num) - 1) DIV 2))
      ==> (!(n':num).
               ((ODD:num->bool) (m:num) /\ (ODD:num->bool) (n:num)) /\
               (ODD:num->bool) (n':num) /\
               (num_coprime:num#num->bool) ((m:num),(n':num)) /\
               (num_coprime:num#num->bool) ((n:num),(n':num))
               ==> (int_mul:int->int->int)
                   ((int_mul:int->int->int)
                    ((jacobi:num#num->int) ((m:num),(n':num)))
                   ((jacobi:num#num->int) ((n':num),(m:num))))
                   ((int_mul:int->int->int)
                    ((jacobi:num#num->int) ((n:num),(n':num)))
                   ((jacobi:num#num->int) ((n':num),(n:num)))) =
                   (int_pow:int->num->int)
                   ((int_neg:int->int) ((int_of_num:num->int)1))
                   (((m:num) * (n:num) - 1) DIV 2 *
                    ((n':num) - 1) DIV 2)) [165]
        by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC []),164;
      (!(n:num).
           (ODD:num->bool) (m:num) /\
           (ODD:num->bool) (n:num) /\
           (num_coprime:num#num->bool) ((m:num),(n:num))
           ==> (int_mul:int->int->int)
               ((jacobi:num#num->int) ((m:num),(n:num)))
               ((jacobi:num#num->int) ((n:num),(m:num))) =
               (int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
               (((m:num) - 1) DIV 2 * ((n:num) - 1) DIV 2)) /\
      (!(n':num).
           (ODD:num->bool) (n:num) /\
           (ODD:num->bool) (n':num) /\
           (num_coprime:num#num->bool) ((n:num),(n':num))
           ==> (int_mul:int->int->int)
               ((jacobi:num#num->int) ((n:num),(n':num)))
               ((jacobi:num#num->int) ((n':num),(n:num))) =
               (int_pow:int->num->int)
               ((int_neg:int->int) ((int_of_num:num->int)1))
               (((n:num) - 1) DIV 2 * ((n':num) - 1) DIV 2))
      ==> (!(n':num).
               ((ODD:num->bool) (m:num) /\ (ODD:num->bool) (n:num)) /\
               (ODD:num->bool) (n':num) /\
               (num_coprime:num#num->bool) ((m:num),(n':num)) /\
               (num_coprime:num#num->bool) ((n:num),(n':num))
               ==> (int_mul:int->int->int)
                   ((int_mul:int->int->int)
                    ((jacobi:num#num->int) ((m:num),(n':num)))
                   ((jacobi:num#num->int) ((n:num),(n':num))))
                   ((int_mul:int->int->int)
                    ((jacobi:num#num->int) ((n':num),(m:num)))
                   ((jacobi:num#num->int) ((n':num),(n:num)))) =
                   (int_pow:int->num->int)
                   ((int_neg:int->int) ((int_of_num:num->int)1))
                   (((m:num) * (n:num) - 1) DIV 2 *
                    ((n':num) - 1) DIV 2)) [166]
        by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [INT_ARITH (parse_term "(a * b) * (c * d):int = (a * c) * (b * d)")]),165;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COPRIME_LMUL; COPRIME_RMUL; ODD_MULT; JACOBI_LMUL; JACOBI_RMUL]),166;
    !(m:num) (m':num).
        (!(n:num).
             (ODD:num->bool) (m:num) /\
             (ODD:num->bool) (n:num) /\
             (num_coprime:num#num->bool) ((m:num),(n:num))
             ==> (int_mul:int->int->int)
                 ((jacobi:num#num->int) ((m:num),(n:num)))
                 ((jacobi:num#num->int) ((n:num),(m:num))) =
                 (int_pow:int->num->int)
                 ((int_neg:int->int) ((int_of_num:num->int)1))
                 (((m:num) - 1) DIV 2 * ((n:num) - 1) DIV 2)) /\
        (!(n:num).
             (ODD:num->bool) (m':num) /\
             (ODD:num->bool) (n:num) /\
             (num_coprime:num#num->bool) ((m':num),(n:num))
             ==> (int_mul:int->int->int)
                 ((jacobi:num#num->int) ((m':num),(n:num)))
                 ((jacobi:num#num->int) ((n:num),(m':num))) =
                 (int_pow:int->num->int)
                 ((int_neg:int->int) ((int_of_num:num->int)1))
                 (((m':num) - 1) DIV 2 * ((n:num) - 1) DIV 2))
        ==> (!(n:num).
                 (ODD:num->bool) ((m:num) * (m':num)) /\
                 (ODD:num->bool) (n:num) /\
                 (num_coprime:num#num->bool)
                 ((m:num) * (m':num),(n:num))
                 ==> (int_mul:int->int->int)
                     ((jacobi:num#num->int)
                     ((m:num) * (m':num),(n:num)))
                     ((jacobi:num#num->int)
                     ((n:num),(m:num) * (m':num))) =
                     (int_pow:int->num->int)
                     ((int_neg:int->int) ((int_of_num:num->int)1))
                     (((m:num) * (m':num) - 1) DIV 2 *
                      ((n:num) - 1) DIV 2)) [167]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "m:num"; parse_term "n:num"]),146;
    (!(n:num).
         (ODD:num->bool) (n:num) /\
         (num_coprime:num#num->bool) (1,(n:num))
         ==> (int_mul:int->int->int)
             ((jacobi:num#num->int) (1,(n:num)))
             ((jacobi:num#num->int) ((n:num),1)) =
             (int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
             (0 * ((n:num) - 1) DIV 2)) /\
    (!(p:num).
         (prime:num->bool) (p:num)
         ==> (!(n:num).
                  (ODD:num->bool) (p:num) /\
                  (ODD:num->bool) (n:num) /\
                  (num_coprime:num#num->bool) ((p:num),(n:num))
                  ==> (int_mul:int->int->int)
                      ((jacobi:num#num->int) ((p:num),(n:num)))
                      ((jacobi:num#num->int) ((n:num),(p:num))) =
                      (int_pow:int->num->int)
                      ((int_neg:int->int) ((int_of_num:num->int)1))
                      (((p:num) - 1) DIV 2 * ((n:num) - 1) DIV 2))) /\
    (!(m:num) (m':num).
         (!(n:num).
              (ODD:num->bool) (m:num) /\
              (ODD:num->bool) (n:num) /\
              (num_coprime:num#num->bool) ((m:num),(n:num))
              ==> (int_mul:int->int->int)
                  ((jacobi:num#num->int) ((m:num),(n:num)))
                  ((jacobi:num#num->int) ((n:num),(m:num))) =
                  (int_pow:int->num->int)
                  ((int_neg:int->int) ((int_of_num:num->int)1))
                  (((m:num) - 1) DIV 2 * ((n:num) - 1) DIV 2)) /\
         (!(n:num).
              (ODD:num->bool) (m':num) /\
              (ODD:num->bool) (n:num) /\
              (num_coprime:num#num->bool) ((m':num),(n:num))
              ==> (int_mul:int->int->int)
                  ((jacobi:num#num->int) ((m':num),(n:num)))
                  ((jacobi:num#num->int) ((n:num),(m':num))) =
                  (int_pow:int->num->int)
                  ((int_neg:int->int) ((int_of_num:num->int)1))
                  (((m':num) - 1) DIV 2 * ((n:num) - 1) DIV 2))
         ==> (!(n:num).
                  (ODD:num->bool) ((m:num) * (m':num)) /\
                  (ODD:num->bool) (n:num) /\
                  (num_coprime:num#num->bool)
                  ((m:num) * (m':num),(n:num))
                  ==> (int_mul:int->int->int)
                      ((jacobi:num#num->int)
                      ((m:num) * (m':num),(n:num)))
                      ((jacobi:num#num->int)
                      ((n:num),(m:num) * (m':num))) =
                      (int_pow:int->num->int)
                      ((int_neg:int->int) ((int_of_num:num->int)1))
                      (((m:num) * (m':num) - 1) DIV 2 *
                       ((n:num) - 1) DIV 2))) [168]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),5,6,167;
    (!(n:num).
         (ODD:num->bool) 0 /\
         (ODD:num->bool) (n:num) /\
         (num_coprime:num#num->bool) (0,(n:num))
         ==> (int_mul:int->int->int)
             ((jacobi:num#num->int) (0,(n:num)))
             ((jacobi:num#num->int) ((n:num),0)) =
             (int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
             ((0 - 1) DIV 2 * ((n:num) - 1) DIV 2)) /\
    (!(n:num).
         (ODD:num->bool) 1 /\
         (ODD:num->bool) (n:num) /\
         (num_coprime:num#num->bool) (1,(n:num))
         ==> (int_mul:int->int->int)
             ((jacobi:num#num->int) (1,(n:num)))
             ((jacobi:num#num->int) ((n:num),1)) =
             (int_pow:int->num->int)
             ((int_neg:int->int) ((int_of_num:num->int)1))
             ((1 - 1) DIV 2 * ((n:num) - 1) DIV 2)) /\
    (!(p:num).
         (prime:num->bool) (p:num)
         ==> (!(n:num).
                  (ODD:num->bool) (p:num) /\
                  (ODD:num->bool) (n:num) /\
                  (num_coprime:num#num->bool) ((p:num),(n:num))
                  ==> (int_mul:int->int->int)
                      ((jacobi:num#num->int) ((p:num),(n:num)))
                      ((jacobi:num#num->int) ((n:num),(p:num))) =
                      (int_pow:int->num->int)
                      ((int_neg:int->int) ((int_of_num:num->int)1))
                      (((p:num) - 1) DIV 2 * ((n:num) - 1) DIV 2))) /\
    (!(m:num) (m':num).
         (!(n:num).
              (ODD:num->bool) (m:num) /\
              (ODD:num->bool) (n:num) /\
              (num_coprime:num#num->bool) ((m:num),(n:num))
              ==> (int_mul:int->int->int)
                  ((jacobi:num#num->int) ((m:num),(n:num)))
                  ((jacobi:num#num->int) ((n:num),(m:num))) =
                  (int_pow:int->num->int)
                  ((int_neg:int->int) ((int_of_num:num->int)1))
                  (((m:num) - 1) DIV 2 * ((n:num) - 1) DIV 2)) /\
         (!(n:num).
              (ODD:num->bool) (m':num) /\
              (ODD:num->bool) (n:num) /\
              (num_coprime:num#num->bool) ((m':num),(n:num))
              ==> (int_mul:int->int->int)
                  ((jacobi:num#num->int) ((m':num),(n:num)))
                  ((jacobi:num#num->int) ((n:num),(m':num))) =
                  (int_pow:int->num->int)
                  ((int_neg:int->int) ((int_of_num:num->int)1))
                  (((m':num) - 1) DIV 2 * ((n:num) - 1) DIV 2))
         ==> (!(n:num).
                  (ODD:num->bool) ((m:num) * (m':num)) /\
                  (ODD:num->bool) (n:num) /\
                  (num_coprime:num#num->bool)
                  ((m:num) * (m':num),(n:num))
                  ==> (int_mul:int->int->int)
                      ((jacobi:num#num->int)
                      ((m:num) * (m':num),(n:num)))
                      ((jacobi:num#num->int)
                      ((n:num),(m:num) * (m':num))) =
                      (int_pow:int->num->int)
                      ((int_neg:int->int) ((int_of_num:num->int)1))
                      (((m:num) * (m':num) - 1) DIV 2 *
                       ((n:num) - 1) DIV 2))) [169]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),168;
    !(m:num) (n:num).
        (ODD:num->bool) (m:num) /\
        (ODD:num->bool) (n:num) /\
        (num_coprime:num#num->bool) ((m:num),(n:num))
        ==> (int_mul:int->int->int)
            ((jacobi:num#num->int) ((m:num),(n:num)))
            ((jacobi:num#num->int) ((n:num),(m:num))) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            (((m:num) - 1) DIV 2 * ((n:num) - 1) DIV 2) [170]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC COMPLETE_FACTOR_INDUCT),169;
    (ODD:num->bool) (m:num) /\
    (ODD:num->bool) (n:num) /\
    (num_coprime:num#num->bool) ((m:num),(n:num))
    ==> (int_mul:int->int->int)
        ((jacobi:num#num->int) ((m:num),(n:num)))
        ((jacobi:num#num->int) ((n:num),(m:num))) =
        (int_pow:int->num->int)
        ((int_neg:int->int) ((int_of_num:num->int)1))
        (((m:num) - 1) DIV 2 * ((n:num) - 1) DIV 2) [171]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun t -> SPEC_TAC (t, t)) [parse_term "n:num"; parse_term "m:num"]),170;
    (num_coprime:num#num->bool) ((m:num),(n:num))
    ==> (ODD:num->bool) (m:num) /\ (ODD:num->bool) (n:num)
    ==> (int_mul:int->int->int)
        ((jacobi:num#num->int) ((m:num),(n:num)))
        ((jacobi:num#num->int) ((n:num),(m:num))) =
        (int_pow:int->num->int)
        ((int_neg:int->int) ((int_of_num:num->int)1))
        (((m:num) - 1) DIV 2 * ((n:num) - 1) DIV 2) [172]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM IMP_CONJ_ALT; GSYM CONJ_ASSOC]),171;
    (ODD:num->bool) (m:num) /\ (ODD:num->bool) (n:num)
    ==> (int_mul:int->int->int)
        ((jacobi:num#num->int) ((m:num),(n:num)))
        ((jacobi:num#num->int) ((n:num),(m:num))) =
        (int_pow:int->num->int)
        ((int_neg:int->int) ((int_of_num:num->int)1))
        (((m:num) - 1) DIV 2 * ((n:num) - 1) DIV 2) [173]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,172;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_ENTIRE; JACOBI_EQ_0]),3,173;
  ~(num_coprime:num#num->bool) ((m:num),(n:num))
  ==> (ODD:num->bool) (m:num) /\ (ODD:num->bool) (n:num)
  ==> (int_mul:int->int->int) ((jacobi:num#num->int) ((m:num),(n:num)))
      ((jacobi:num#num->int) ((n:num),(m:num))) =
      (int_of_num:num->int)0 [174]
  proof
    assume ~(num_coprime:num#num->bool) ((m:num),(n:num)) [175];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_ENTIRE; JACOBI_EQ_0]),175;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,174;
|miz}));;

let JACOBI_RECIPROCITY = Miz3_inline.prove
 (`!m n. ODD m /\ ODD n
         ==> jacobi(n,m) =
             if coprime(m,n)
             then --(&1) pow ((m - 1) DIV 2 * (n - 1) DIV 2) * jacobi(m,n)
             else &0`,
  ("@binding:Library/jacobi.ml:774:4:JACOBI_RECIPROCITY:0", {miz|!(m:num) (n:num). (ODD m /\ ODD n
==> jacobi (n,m) =
    (if coprime (m,n)
     then -- &1 pow ((m - 1) DIV 2 * (n - 1) DIV 2) * jacobi (m,n)
     else &0))
proof
  let m n be num;
  assume ODD m /\ ODD n [hyp];
  now [first]
    assume coprime (m,n) [hyp2];
    thus jacobi (n,m) = -- &1 pow ((m - 1) DIV 2 * (n - 1) DIV 2) * jacobi (m,n)
    proof
      jacobi (m,n) pow 2 = &1 /\
      jacobi (n,m) pow 2 = &1 /\
      jacobi (m,n) * jacobi (n,m) = -- &1 pow ((m - 1) DIV 2 * (n - 1) DIV 2) [sufficient]
      proof
        jacobi (m,n) pow 2 = &1 /\ jacobi (n,m) pow 2 = &1 [sufficient2]
        proof
          thus jacobi (m,n) pow 2 = &1
          proof
            (jacobi (m,n) = -- &1 \/ jacobi (m,n) = &0 \/ jacobi (m,n) = &1) /\
            ~(jacobi (m,n) = &0) [sufficient5] by (REWRITE_TAC [JACOBI_CASES] THEN ASM_REWRITE_TAC [JACOBI_EQ_0]), hyp, hyp2;
          qed by MATCH_MP_TAC
            (INT_RING
               (parse_term
                  "(x:int = -- &1 \\/ x = &0 \\/ x = &1) /\\ ~(x = &0) ==> x pow 2 = &1")), hyp, hyp2, sufficient5;
          thus jacobi (n,m) pow 2 = &1
          proof
            ~(jacobi (n,m) = &0) [sufficient4] by (ASM_REWRITE_TAC [JACOBI_EQ_0] THEN ASM_MESON_TAC [ODD; COPRIME_SYM]), hyp, hyp2;
            (jacobi (n,m) = -- &1 \/ jacobi (n,m) = &0 \/ jacobi (n,m) = &1) /\
            ~(jacobi (n,m) = &0) [sufficient3] by REWRITE_TAC [JACOBI_CASES], sufficient4;
          qed by MATCH_MP_TAC
            (INT_RING
               (parse_term
                  "(x:int = -- &1 \\/ x = &0 \\/ x = &1) /\\ ~(x = &0) ==> x pow 2 = &1")), hyp, hyp2, sufficient3;
        end;
      qed by ASM_SIMP_TAC [JACOBI_RECIPROCITY_ALT], hyp, hyp2, sufficient2;
    qed by MATCH_MP_TAC
      (INT_RING
         (parse_term
            "!x y:int.\n        x pow 2 = &1 /\\ y pow 2 = &1 /\\ x * y = z\n        ==> y = z * x")), hyp, hyp2, sufficient;
  end;
  now [second]
    assume ~coprime (m,n) [hyp3];
    thus jacobi (n,m) = &0 by ASM_MESON_TAC [JACOBI_EQ_0; COPRIME_SYM], hyp, hyp3;
  end;
qed by COND_CASES_TAC, hyp, first, second;
|miz}));;

let JACOBI_EQ_1 = Miz3_inline.prove
 (`!n a. coprime(a,n) /\ (?x. (x EXP 2 == a) (mod n))
         ==> jacobi(a,n) = &1`,
  ("@binding:Library/jacobi.ml:792:4:JACOBI_EQ_1:0", {miz|!(n:num) (a:num). (coprime (a,n) /\ (exists x. (x EXP 2 == a) (mod n))
==> jacobi (a,n) = &1)
proof
  let n a be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_SIMP_TAC [COPRIME_0; JACOBI_1], case_hyp;
  suppose ~(n = 0) [case_hyp2];
    assume coprime (a,n) /\ (exists x. (x EXP 2 == a) (mod n)) [hyp];
    iproduct {p | prime p /\ p divides n}
    (\p.
         (if p divides a
          then &0
          else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) pow
         index p n) =
    &1 [sufficient]
    proof
      forall x.
          x IN {p | prime p /\ p divides n}
          ==> (\p.
                   (if p divides a
                    then (&0 :int)
                    else if exists x. (x EXP 2 == a) (mod p)
                         then &1
                         else -- &1) pow
                   index p n)
              x =
              &1 [sufficient2]
      proof
        forall p.
            prime p /\ p divides n
            ==> (if p divides a
                 then (&0 :int)
                 else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) pow
                index p n =
                &1 [sufficient3]
        proof
          let p be num;
          assume prime p /\ p divides n [hyp2];
          (if p divides a
           then (&0 :int)
           else if exists x. (x EXP 2 == a) (mod p) then &1 else -- &1) =
          &1 [sufficient4]
          proof
            now [first]
              assume p divides a [hyp3];
              thus (&0 :int) = &1 by ASM_MESON_TAC [COPRIME_PRIME_EQ], case_hyp2, hyp, hyp2, hyp3;
            end;
            now [second]
              assume ~(p divides a) [hyp4];
              thus (if exists x. (x EXP 2 == a) (mod p) then (&1 :int) else -- (&1 :int)) =
              (&1 :int)
              proof
                (&1 :int) = (&1 :int) [first2] by REWRITE_TAC [];
                now [second2]
                  assume ~(exists x. (x EXP 2 == a) (mod p)) [hyp6];
                  thus -- (&1 :int) = (&1 :int) by ASM_MESON_TAC
                    [NUMBER_RULE
                       (parse_term "(a == b) (mod m) /\\ n divides m ==> (a == b) (mod n)")], case_hyp2, hyp, hyp2, hyp4, hyp6;
                end;
              qed by COND_CASES_TAC, case_hyp2, hyp, hyp2, hyp4, first2, second2;
            end;
          qed by COND_CASES_TAC, case_hyp2, hyp, hyp2, first, second;
        qed by MATCH_MP_TAC (MESON [INT_POW_ONE] (parse_term "x:int = &1 ==> x pow n = &1")), sufficient4;
      qed by REWRITE_TAC [FORALL_IN_GSPEC], sufficient3;
    qed by MATCH_MP_TAC IPRODUCT_EQ_1, sufficient2;
  qed by ASM_REWRITE_TAC [jacobi], case_hyp2, hyp, sufficient;
end;
|miz}));;

let JACOBI_NE_MINUS1 = Miz3_inline.prove
 (`!n a. (?x. (x EXP 2 == a) (mod n)) ==> ~(jacobi(a,n) = -- &1)`,
  ("@binding:Library/jacobi.ml:805:4:JACOBI_NE_MINUS1:0", {miz|forall n a.
    (exists x. (x EXP 2 == a) (mod n)) ==> ~(jacobi (a,n) = -- &1)
proof
  let n a be num;
  cases;
  suppose coprime (a,n) [case_hyp];
  qed by (ASM_SIMP_TAC [JACOBI_ZERO; JACOBI_EQ_1] THEN CONV_TAC INT_REDUCE_CONV), case_hyp;
  suppose ~coprime (a,n) [case_hyp2];
  qed by (ASM_SIMP_TAC [JACOBI_ZERO; JACOBI_EQ_1] THEN CONV_TAC INT_REDUCE_CONV), case_hyp2;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Integer version. The totalization at zero is a bit blunter; it's hard to  *)
(* keep all the nice properties in the light of -1 * -1 = 1; we prioritize   *)
(* simple complete multiplicativity over the relation with coprimality.      *)
(* ------------------------------------------------------------------------- *)

let int_jacobi = new_definition
 `int_jacobi(a,n) =
        if n = &0 then &0
        else jacobi(num_of_int(a rem n),num_of_int(abs n))`;;

let INT_JACOBI_RNEG = Miz3_inline.prove
 (`!a n. int_jacobi(a,--n) = int_jacobi(a,n)`,
  ("@binding:Library/jacobi.ml:821:4:INT_JACOBI_RNEG:0", {miz|forall a n. int_jacobi (a,--n) = int_jacobi (a,n) by REWRITE_TAC [int_jacobi; INT_ABS_NEG; INT_NEG_EQ_0; INT_REM_RNEG];
|miz}));;

let INT_JACOBI_RABS = Miz3_inline.prove
 (`!a n. int_jacobi(a,abs n) = int_jacobi(a,n)`,
  ("@binding:Library/jacobi.ml:825:4:INT_JACOBI_RABS:0", {miz|forall a n. int_jacobi (a,abs n) = int_jacobi (a,n) by REWRITE_TAC [int_jacobi; INT_ABS_ABS; INT_REM_RABS; INT_ABS_ZERO];
|miz}));;

let INT_JACOBI_NUMS = Miz3_inline.prove
 (`!a n. int_jacobi(&a,&n) = if n = 0 /\ a = 1 then &0 else jacobi(a,n)`,
  ("@binding:Library/jacobi.ml:829:4:INT_JACOBI_NUMS:0", {miz|forall a n.
    int_jacobi (&a,&n) = (if n = 0 /\ a = 1 then &0 else jacobi (a,n))
proof
  let a n be num;
  cases;
  suppose n = 0 [case_hyp];
    cases;
    suppose a = 1 [case_hyp2];
    qed by ASM_REWRITE_TAC [int_jacobi; JACOBI_0; JACOBI_1; INT_OF_NUM_EQ], case_hyp, case_hyp2;
    suppose ~(a = 1) [case_hyp3];
    qed by ASM_REWRITE_TAC [int_jacobi; JACOBI_0; JACOBI_1; INT_OF_NUM_EQ], case_hyp, case_hyp3;
  end;
  suppose ~(n = 0) [case_hyp4];
    cases;
    suppose a = 1 [case_hyp5];
      jacobi (1 MOD n,n) = &1 [sufficient2] by ASM_REWRITE_TAC [INT_OF_NUM_EQ; JACOBI_0; MOD_ZERO; JACOBI_MOD; JACOBI_1];
      jacobi (num_of_int (&1 rem &n),num_of_int (abs (&n))) = &1 [sufficient] by REWRITE_TAC [int_jacobi; INT_ABS_NUM; INT_OF_NUM_REM; NUM_OF_INT_OF_NUM], sufficient2;
    qed by ASM_REWRITE_TAC [int_jacobi; JACOBI_0; JACOBI_1; INT_OF_NUM_EQ], case_hyp4, case_hyp5, sufficient;
    suppose ~(a = 1) [case_hyp6];
      jacobi (a MOD n,n) = jacobi (a,n) [sufficient4] by ASM_REWRITE_TAC [INT_OF_NUM_EQ; JACOBI_0; MOD_ZERO; JACOBI_MOD; JACOBI_1];
      jacobi (num_of_int (&a rem &n),num_of_int (abs (&n))) = jacobi (a,n) [sufficient3] by REWRITE_TAC [int_jacobi; INT_ABS_NUM; INT_OF_NUM_REM; NUM_OF_INT_OF_NUM], sufficient4;
    qed by ASM_REWRITE_TAC [int_jacobi; JACOBI_0; JACOBI_1; INT_OF_NUM_EQ], case_hyp4, case_hyp6, sufficient3;
  end;
end;
|miz}));;

let INT_JACOBI_BOUND = Miz3_inline.prove
 (`!a n. abs(int_jacobi(a,n)) <= &1`,
  ("@binding:Library/jacobi.ml:836:4:INT_JACOBI_BOUND:0", {miz|forall a n. abs (int_jacobi (a,n)) <= &1
proof
  let a n be int;
  abs
  (if n = &0
   then &0
   else jacobi (num_of_int (a rem n),num_of_int (abs n))) <=
  &1 [sufficient]
  proof
    now [sufficient2]
      assume n = &0 [hyp];
      thus abs (&0 :int) <= &1 by CONV_TAC INT_REDUCE_CONV, hyp;
    end;
  qed by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [JACOBI_BOUND])), sufficient2;
qed by REWRITE_TAC [int_jacobi], sufficient;
|miz}));;

let INT_JACOBI_CASES = Miz3_inline.prove
 (`!a n. int_jacobi(a,n) = -- &1 \/
         int_jacobi(a,n) = &0 \/
         int_jacobi(a,n) = &1`,
  ("@binding:Library/jacobi.ml:842:4:INT_JACOBI_CASES:0", {miz|!(a:int) (n:int). (int_jacobi (a,n) = -- &1 \/
int_jacobi (a,n) = &0 \/
int_jacobi (a,n) = &1)
proof
  let a n be int;
qed by (REWRITE_TAC [int_jacobi] THEN REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [JACOBI_CASES])));
|miz}));;

let INT_JACOBI_CONG = Miz3_inline.prove
 (`!a b n. (a == b) (mod n) ==> int_jacobi(a,n) = int_jacobi(b,n)`,
  ("@binding:Library/jacobi.ml:850:4:INT_JACOBI_CONG:0", {miz|forall a b n. (a == b) (mod n) ==> int_jacobi (a,n) = int_jacobi (b,n)
proof
  let a b n be int;
  (a == b) (mod n)
  ==> (if n = &0
       then &0
       else jacobi (num_of_int (a rem n),num_of_int (abs n))) =
      (if n = &0
       then &0
       else jacobi (num_of_int (b rem n),num_of_int (abs n))) [sufficient]
  proof
    (a == b) (mod n)
    ==> &0 =
        (if true
         then &0
         else jacobi (num_of_int (b rem n),num_of_int (abs n))) [first] by ASM_SIMP_TAC [INT_CONG_MOD_0];
    now [second]
      assume ~(n = &0) [hyp2];
      thus (a == b) (mod n)
      ==> jacobi (num_of_int (a rem n),num_of_int (abs n)) =
          (if false
           then &0
           else jacobi (num_of_int (b rem n),num_of_int (abs n))) by (ASM_SIMP_TAC [INT_CONG_MOD_0] THEN SIMP_TAC [GSYM INT_REM_EQ]), hyp2;
    end;
  qed by COND_CASES_TAC, first, second;
qed by REWRITE_TAC [int_jacobi], sufficient;
|miz}));;

let INT_JACOBI_REM_GEN = Miz3_inline.prove
 (`!a m n. n divides m ==> int_jacobi(a rem m,n) = int_jacobi(a,n)`,
  ("@binding:Library/jacobi.ml:856:4:INT_JACOBI_REM_GEN:0", {miz|forall a m n. n divides m ==> int_jacobi (a rem m,n) = int_jacobi (a,n)
proof
  let a m n be int;
  assume n divides m [hyp];
  (a rem m == a) (mod m) [sufficient2] by REWRITE_TAC [INT_CONG_LREM; INT_CONG_REFL];
  (a rem m == a) (mod n) [sufficient] by FIRST_X_ASSUM
    ((o) MATCH_MP_TAC
       (MATCH_MP
          (NUMBER_RULE
             (parse_term
                "(n:int) divides m ==> (x == y) (mod m) ==> (x == y) (mod n)")))), hyp, sufficient2;
qed by MATCH_MP_TAC INT_JACOBI_CONG, sufficient;
|miz}));;

let INT_JACOBI_REM = Miz3_inline.prove
 (`!a n. int_jacobi(a rem n,n) = int_jacobi(a,n)`,
  ("@binding:Library/jacobi.ml:863:4:INT_JACOBI_REM:0", {miz|forall a n. int_jacobi (a rem n,n) = int_jacobi (a,n) by SIMP_TAC [INT_JACOBI_REM_GEN; INT_DIVIDES_REFL];
|miz}));;

let INT_JACOBI_1 = Miz3_inline.prove
 (`(!n. int_jacobi(&1,n) = if n = &0 then &0 else &1) /\
   (!a. int_jacobi(a,&1) = &1)`,
  ("@binding:Library/jacobi.ml:867:4:INT_JACOBI_1:0", {miz|(forall n. int_jacobi (&1,n) = (if n = &0 then &0 else &1)) /\
(forall a. int_jacobi (a,&1) = &1)
proof
  (forall n.
       (if n = (&0 :int)
        then (&0 :int)
        else jacobi (num_of_int (&1 rem n),num_of_int (abs n))) =
       (if n = (&0 :int) then (&0 :int) else &1)) /\
  (forall a.
       (if &1 = (&0 :int)
        then (&0 :int)
        else jacobi (num_of_int (a rem &1),num_of_int (abs (&1)))) =
       &1) [sufficient]
  proof
    (forall n.
         (if n = &0
          then &0
          else jacobi (num_of_int (&1 rem n),num_of_int (abs n))) =
         (if n = &0 then &0 else &1)) /\
    (forall a. jacobi (num_of_int (a rem &1),num_of_int (&1)) = &1) [sufficient2]
    proof
      forall n.
          (if n = &0
           then &0
           else jacobi (num_of_int (&1 rem n),num_of_int (abs n))) =
          (if n = &0 then &0 else &1) [sufficient3]
      proof
        let n be int;
        (&0 :int) = (if true then (&0 :int) else &1) [first] by ASM_REWRITE_TAC [];
        now [second]
          assume ~(n = &0) [hyp2];
          thus jacobi (num_of_int (&1 rem n),num_of_int (abs n)) =
          (if false then &0 else &1)
          proof
            jacobi (num_of_int (&1 rem n),num_of_int (abs n)) = &1 [sufficient4]
            proof
              cases;
              suppose abs n = &1 [case_hyp];
              qed by ASM_REWRITE_TAC [NUM_OF_INT_OF_NUM; JACOBI_1], case_hyp;
              suppose ~(abs n = &1) [case_hyp2];
                &1 rem n = &1 [first2] by (REWRITE_TAC [INT_REM_EQ_SELF] THEN ASM_INT_ARITH_TAC), hyp2, case_hyp2;
                jacobi (num_of_int (&1),num_of_int (abs n)) = &1 [second2] by REWRITE_TAC [NUM_OF_INT_OF_NUM; JACOBI_1];
              qed by SUBGOAL_THEN (parse_term "&1 rem n = &1") SUBST1_TAC, hyp2, case_hyp2, first2, second2;
            end;
          qed by ASM_REWRITE_TAC [], hyp2, sufficient4;
        end;
      qed by COND_CASES_TAC, first, second;
    qed by REWRITE_TAC [NUM_OF_INT_OF_NUM; JACOBI_1], sufficient3;
  qed by CONV_TAC INT_REDUCE_CONV, sufficient2;
qed by REWRITE_TAC [int_jacobi], sufficient;
|miz}));;

let INT_JACOBI_0 = Miz3_inline.prove
 (`(!n. int_jacobi(&0,n) = if abs n = &1 then &1 else &0) /\
   (!a. int_jacobi(a,&0) = &0)`,
  ("@binding:Library/jacobi.ml:881:4:INT_JACOBI_0:0", {miz|(forall n. int_jacobi (&0,n) = (if abs n = &1 then &1 else &0)) /\
(forall a. int_jacobi (a,&0) = &0)
proof
  now [first]
    let n be int;
    thus int_jacobi (&0,n) = (if abs n = &1 then &1 else &0)
    proof
      (if n = &0
       then &0
       else jacobi (num_of_int (&0 rem n),num_of_int (abs n))) =
      (if abs n = &1 then &1 else &0) [sufficient]
      proof
        now [first2]
          assume n = &0 [hyp];
          thus (&0 :int) = (if abs n = &1 then &1 else (&0 :int))
          proof
            (&0 :int) = (if abs (&0 :int) = &1 then &1 else (&0 :int)) [sufficient2] by CONV_TAC INT_REDUCE_CONV, hyp;
          qed by ASM_REWRITE_TAC [INT_REM_ZERO], hyp, sufficient2;
        end;
        now [second]
          assume ~(n = &0) [hyp2];
          thus jacobi (num_of_int (&0 rem n),num_of_int (abs n)) =
          (if abs n = &1 then &1 else &0)
          proof
            (if num_of_int (abs n) = 1 then (&1 :int) else &0) =
            (if abs n = (&1 :int) then (&1 :int) else &0) [sufficient4] by SIMP_TAC [GSYM INT_OF_NUM_EQ; INT_OF_NUM_OF_INT; INT_ABS_POS];
            jacobi (num_of_int (&0),num_of_int (abs n)) =
            (if abs n = &1 then &1 else &0) [sufficient3] by REWRITE_TAC [NUM_OF_INT_OF_NUM; JACOBI_0], sufficient4;
          qed by ASM_REWRITE_TAC [INT_REM_ZERO], hyp2, sufficient3;
        end;
      qed by COND_CASES_TAC, first2, second;
    qed by REWRITE_TAC [int_jacobi], sufficient;
  end;
  now [second2]
    let a be int;
    thus int_jacobi (a,&0) = &0 by REWRITE_TAC [int_jacobi];
  end;
qed by REPEAT STRIP_TAC, first, second2;
|miz}));;

let INT_JACOBI_RMUL = Miz3_inline.prove
 (`!a m n. int_jacobi(a,m * n) = int_jacobi(a,m) * int_jacobi(a,n)`,
  ("@binding:Library/jacobi.ml:890:4:INT_JACOBI_RMUL:0", {miz|forall a m n.
    int_jacobi (a,m * n) = int_jacobi (a,m) * int_jacobi (a,n)
proof
  let a m n be int;
  cases;
  suppose m = &0 [case_hyp];
  qed by ASM_REWRITE_TAC [INT_JACOBI_0; INT_MUL_LZERO], case_hyp;
  suppose ~(m = &0) [case_hyp2];
    cases;
    suppose n = &0 [case_hyp3];
    qed by ASM_REWRITE_TAC [INT_JACOBI_0; INT_MUL_RZERO], case_hyp3;
    suppose ~(n = &0) [case_hyp4];
      jacobi (num_of_int (a rem (m * n)),num_of_int (abs m * abs n)) =
      jacobi (num_of_int (a rem m),num_of_int (abs m)) *
      jacobi (num_of_int (a rem n),num_of_int (abs n)) [sufficient]
      proof
        jacobi (num_of_int (a rem (m * n)),num_of_int (abs m)) *
        jacobi (num_of_int (a rem (m * n)),num_of_int (abs n)) =
        jacobi (num_of_int (a rem m),num_of_int (abs m)) *
        jacobi (num_of_int (a rem n),num_of_int (abs n)) [sufficient2]
        proof
          jacobi (num_of_int (a rem (m * n)),num_of_int (abs m)) =
          jacobi (num_of_int (a rem m),num_of_int (abs m)) [first]
          proof
            (a rem (m * n) == a rem m) (mod m) [sufficient6] by (REWRITE_TAC [GSYM INT_REM_EQ] THEN REWRITE_TAC [INT_REM_REM_MUL; INT_REM_REM]), case_hyp2, case_hyp4;
            (a rem (m * n) == a rem m) (mod abs m) [sufficient5] by REWRITE_TAC [INT_CONG_MOD_ABS], sufficient6;
            (((((==) :int->int->(int->int->bool)->bool)
               ((int_of_num :num->int)
                ((num_of_int :int->num)
                 ((((rem) :int->int->int) (a :int))
                  (((int_mul :int->int->int) (m :int)) (n :int))))))
              ((int_of_num :num->int)
               ((num_of_int :int->num)
                ((((rem) :int->int->int) (a :int)) (m :int)))))
             ((int_mod :int->int->int->bool)
              ((int_of_num :num->int)
               ((num_of_int :int->num) ((int_abs :int->int) (m :int)))))) [sufficient4] by ASM_SIMP_TAC [INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVISION; INT_ENTIRE], case_hyp2, case_hyp4, sufficient5;
            (num_of_int (a rem (m * n)) == num_of_int (a rem m))
            (mod num_of_int (abs m)) [sufficient3] by REWRITE_TAC [num_congruent], sufficient4;
          qed by MATCH_MP_TAC JACOBI_CONG, sufficient3;
          jacobi (num_of_int (a rem (m * n)),num_of_int (abs n)) =
          jacobi (num_of_int (a rem n),num_of_int (abs n)) [second]
          proof
            (a rem (m * n) == a rem n) (mod n) [sufficient10] by (REWRITE_TAC [GSYM INT_REM_EQ] THEN REWRITE_TAC [INT_REM_REM_MUL; INT_REM_REM]), case_hyp2, case_hyp4;
            (a rem (m * n) == a rem n) (mod abs n) [sufficient9] by REWRITE_TAC [INT_CONG_MOD_ABS], sufficient10;
            (((((==) :int->int->(int->int->bool)->bool)
               ((int_of_num :num->int)
                ((num_of_int :int->num)
                 ((((rem) :int->int->int) (a :int))
                  (((int_mul :int->int->int) (m :int)) (n :int))))))
              ((int_of_num :num->int)
               ((num_of_int :int->num)
                ((((rem) :int->int->int) (a :int)) (n :int)))))
             ((int_mod :int->int->int->bool)
              ((int_of_num :num->int)
               ((num_of_int :int->num) ((int_abs :int->int) (n :int)))))) [sufficient8] by ASM_SIMP_TAC [INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVISION; INT_ENTIRE], case_hyp2, case_hyp4, sufficient9;
            (num_of_int (a rem (m * n)) == num_of_int (a rem n))
            (mod num_of_int (abs n)) [sufficient7] by REWRITE_TAC [num_congruent], sufficient8;
          qed by MATCH_MP_TAC JACOBI_CONG, sufficient7;
        qed by BINOP_TAC, case_hyp2, case_hyp4, first, second;
      qed by SIMP_TAC [NUM_OF_INT_MUL; INT_ABS_POS; JACOBI_RMUL], case_hyp2, case_hyp4, sufficient2;
    qed by ASM_REWRITE_TAC [int_jacobi; INT_ENTIRE; INT_ABS_MUL], case_hyp2, case_hyp4, sufficient;
  end;
end;
|miz}));;

let INT_JACOBI_LMUL = Miz3_inline.prove
 (`!a b n. int_jacobi(a * b,n) = int_jacobi(a,n) * int_jacobi(b,n)`,
  ("@binding:Library/jacobi.ml:904:4:INT_JACOBI_LMUL:0", {miz|forall a b n.
    int_jacobi (a * b,n) = int_jacobi (a,n) * int_jacobi (b,n)
proof
  let a b n be int;
  cases;
  suppose n = &0 [case_hyp];
  qed by ASM_REWRITE_TAC [INT_JACOBI_0; INT_MUL_LZERO], case_hyp;
  suppose ~(n = &0) [case_hyp2];
    ((a * b) rem n == a rem n * b rem n) (mod n) [sufficient4] by REWRITE_TAC [GSYM INT_REM_EQ; INT_REM_REM; INT_MUL_REM];
    (((((==) :int->int->(int->int->bool)->bool)
       ((int_of_num :num->int)
        ((num_of_int :int->num)
         ((((rem) :int->int->int)
           (((int_mul :int->int->int) (a :int)) (b :int))) (n :int)))))
      ((int_of_num :num->int)
       ((((*) :num->num->num)
         ((num_of_int :int->num)
          ((((rem) :int->int->int) (a :int)) (n :int))))
        ((num_of_int :int->num)
         ((((rem) :int->int->int) (b :int)) (n :int))))))
     ((int_mod :int->int->int->bool)
      ((int_of_num :num->int)
       ((num_of_int :int->num) ((int_abs :int->int) (n :int)))))) [sufficient3] by ASM_SIMP_TAC
      [INT_OF_NUM_OF_INT;
      INT_LE_MUL;
      INT_DIVISION;
      INT_ABS_POS;
      GSYM INT_OF_NUM_MUL;
      INT_CONG_MOD_ABS], case_hyp2, sufficient4;
    (num_of_int ((a * b) rem n) ==
     num_of_int (a rem n) * num_of_int (b rem n))
    (mod num_of_int (abs n)) [sufficient2] by REWRITE_TAC [num_congruent], sufficient3;
    jacobi (num_of_int ((a * b) rem n),num_of_int (abs n)) =
    jacobi (num_of_int (a rem n) * num_of_int (b rem n),num_of_int (abs n)) [sufficient] by MATCH_MP_TAC JACOBI_CONG, sufficient2;
  qed by ASM_REWRITE_TAC [int_jacobi; GSYM JACOBI_LMUL], case_hyp2, sufficient;
end;
|miz}));;

let INT_JACOBI_RPOW = Miz3_inline.prove
 (`!a n k. int_jacobi(a,n pow k) = int_jacobi(a,n) pow k`,
  ("@binding:Library/jacobi.ml:914:4:INT_JACOBI_RPOW:0", {miz|forall a n k. int_jacobi (a,n pow k) = int_jacobi (a,n) pow k
proof
  let a be int;
  let n be int;
  int_jacobi (a,n pow 0) = int_jacobi (a,n) pow 0 [base] by ASM_REWRITE_TAC [INT_JACOBI_RMUL; INT_JACOBI_1; INT_POW];
  now [step]
    let k be num;
    assume int_jacobi (a,n pow k) = int_jacobi (a,n) pow k [hyp];
    thus int_jacobi (a,n pow SUC k) = int_jacobi (a,n) pow SUC k by ASM_REWRITE_TAC [INT_JACOBI_RMUL; INT_JACOBI_1; INT_POW], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let INT_JACOBI_LPOW = Miz3_inline.prove
 (`!a n k. int_jacobi(a pow k,n) =
           if n = &0 then &0 else int_jacobi(a,n) pow k`,
  ("@binding:Library/jacobi.ml:919:4:INT_JACOBI_LPOW:0", {miz|forall a n k.
    int_jacobi (a pow k,n) =
    (if n = &0 then &0 else int_jacobi (a,n) pow k)
proof
  let a be int;
  let n be int;
  int_jacobi (a pow 0,n) =
  (if n = &0 then &0 else int_jacobi (a,n) pow 0) [base] by ASM_REWRITE_TAC [INT_JACOBI_LMUL; INT_JACOBI_1; INT_POW];
  now [step]
    let k be num;
    assume int_jacobi (a pow k,n) =
    (if n = &0 then &0 else int_jacobi (a,n) pow k) [hyp];
    thus int_jacobi (a pow SUC k,n) =
    (if n = &0 then &0 else int_jacobi (a,n) pow SUC k)
    proof
      int_jacobi (a,n) * &0 =
      (if true then &0 else int_jacobi (a,n) * int_jacobi (a,n) pow k) [first] by ASM_REWRITE_TAC [INT_MUL_RZERO];
      int_jacobi (a,n) * int_jacobi (a,n) pow k =
      (if false then &0 else int_jacobi (a,n) * int_jacobi (a,n) pow k) [second] by ASM_REWRITE_TAC [INT_MUL_RZERO];
      int_jacobi (a,n) * (if n = &0 then &0 else int_jacobi (a,n) pow k) =
      (if n = &0 then &0 else int_jacobi (a,n) * int_jacobi (a,n) pow k) [sufficient] by COND_CASES_TAC, hyp, first, second;
    qed by ASM_REWRITE_TAC [INT_JACOBI_LMUL; INT_JACOBI_1; INT_POW], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let INT_JACOBI_2 = Miz3_inline.prove
 (`!a. int_jacobi(a,&2) = a rem &2`,
  ("@binding:Library/jacobi.ml:926:4:INT_JACOBI_2:0", {miz|forall a. int_jacobi (a,&2) = a rem &2
proof
  let a be int;
  int_jacobi (a rem &2,&2) = a rem &2 [sufficient]
  proof
    a rem &2 = &0 \/ a rem &2 = &1 ==> int_jacobi (a rem &2,&2) = a rem &2 [sufficient2]
    proof
      now [first]
        assume a rem &2 = &0 [hyp];
        thus int_jacobi (a rem &2,&2) = a rem &2 by (ASM_REWRITE_TAC [INT_JACOBI_NUMS; JACOBI_2_CASES] THEN CONV_TAC NUM_REDUCE_CONV), hyp;
      end;
      now [second]
        assume a rem &2 = &1 [hyp2];
        thus int_jacobi (a rem &2,&2) = a rem &2 by (ASM_REWRITE_TAC [INT_JACOBI_NUMS; JACOBI_2_CASES] THEN CONV_TAC NUM_REDUCE_CONV), hyp2;
      end;
    qed by STRIP_TAC, first, second;
  qed by MP_TAC (SPEC (parse_term "a:int") INT_REM_2_CASES), sufficient2;
qed by ONCE_REWRITE_TAC [GSYM INT_JACOBI_REM], sufficient;
|miz}));;

let INT_JACOBI_POW_2 = Miz3_inline.prove
 (`!a k. int_jacobi(a,&2 pow k) = if k = 0 then &1 else a rem &2`,
  ("@binding:Library/jacobi.ml:933:4:INT_JACOBI_POW_2:0", {miz|forall a k. int_jacobi (a,&2 pow k) = (if k = 0 then &1 else a rem &2)
proof
  let a be int;
  let k be num;
  (a rem &2) pow k = (if k = 0 then &1 else a rem &2) [sufficient]
  proof
    now [first]
      assume k = 0 [hyp];
      thus (a rem &2) pow k = &1 by ASM_REWRITE_TAC [INT_POW], hyp;
    end;
    now [second]
      assume ~(k = 0) [hyp2];
      thus (a rem &2) pow k = a rem &2
      proof
        a rem &2 = &0 \/ a rem &2 = &1 ==> (a rem &2) pow k = a rem &2 [sufficient2]
        proof
          now [first2]
            assume a rem &2 = &0 [hyp3];
            thus (a rem &2) pow k = a rem &2 by ASM_REWRITE_TAC [INT_POW_ZERO; INT_POW_ONE], hyp2, hyp3;
          end;
          now [second2]
            assume a rem &2 = &1 [hyp4];
            thus (a rem &2) pow k = a rem &2 by ASM_REWRITE_TAC [INT_POW_ZERO; INT_POW_ONE], hyp4;
          end;
        qed by STRIP_TAC, hyp2, first2, second2;
      qed by MP_TAC (SPEC (parse_term "a:int") INT_REM_2_CASES), hyp2, sufficient2;
    end;
  qed by COND_CASES_TAC, first, second;
qed by REWRITE_TAC [INT_JACOBI_RPOW; INT_JACOBI_2], sufficient;
|miz}));;

let INT_JACOBI_EQ_0 = Miz3_inline.prove
 (`!a n. int_jacobi(a,n) = &0 <=> coprime(a,n) ==> n = &0`,
  ("@binding:Library/jacobi.ml:940:4:INT_JACOBI_EQ_0:0", {miz|forall a n. int_jacobi (a,n) = &0 <=> coprime (a,n) ==> n = &0
proof
  let a n be int;
  cases;
  suppose n = &0 [case_hyp];
  qed by ASM_REWRITE_TAC [INT_JACOBI_0], case_hyp;
  suppose ~(n = &0) [case_hyp2];
    int_jacobi (a,n) = &0 <=> ~coprime (a,n) [sufficient]
    proof
      int_jacobi (a,abs n) = &0 <=> ~coprime (a,abs n) [sufficient2]
      proof
        int_jacobi (a rem abs n,abs n) = &0 <=> ~coprime (a rem abs n,abs n) [sufficient3]
        proof
          &0 <= a rem abs n [first] by ASM_SIMP_TAC [INT_DIVISION; INT_ABS_ZERO], case_hyp2;
          &0 <= a rem abs n
          ==> (int_jacobi (a rem abs n,abs n) = &0 <=>
               ~coprime (a rem abs n,abs n)) [second]
          proof
            forall x.
                &0 <= x ==> (int_jacobi (x,abs n) = &0 <=> ~coprime (x,abs n)) [sufficient4]
            proof
              &0 <= abs n /\ ~(abs n = &0) [first2] by ASM_INT_ARITH_TAC, case_hyp2;
              &0 <= abs n /\ ~(abs n = &0)
              ==> (forall x.
                       &0 <= x ==> (int_jacobi (x,abs n) = &0 <=> ~coprime (x,abs n))) [second2]
              proof
                forall n.
                    ~(&n = (&0 :int))
                    ==> (forall n'.
                             int_jacobi (&n',&n) = (&0 :int) <=> ~coprime (&n',&n)) [sufficient7] by (SIMP_TAC [INT_OF_NUM_EQ; INT_JACOBI_NUMS; GSYM num_coprime] THEN SIMP_TAC [JACOBI_EQ_0]), case_hyp2;
                forall y.
                    &0 <= y
                    ==> ~(y = &0)
                    ==> (forall x.
                             &0 <= x ==> (int_jacobi (x,y) = &0 <=> ~coprime (x,y))) [sufficient6] by REWRITE_TAC [GSYM INT_FORALL_POS], sufficient7;
                &0 <= abs n
                ==> ~(abs n = &0)
                ==> (forall x.
                         &0 <= x ==> (int_jacobi (x,abs n) = &0 <=> ~coprime (x,abs n))) [sufficient5] by SPEC_TAC ((parse_term "abs n:int"), (parse_term "y:int")), case_hyp2, sufficient6;
              qed by REWRITE_TAC [IMP_CONJ], sufficient5;
            qed by SUBGOAL_THEN (parse_term "&0 <= abs(n:int) /\\ ~(abs n = &0)") MP_TAC, case_hyp2, first2, second2;
          qed by SPEC_TAC ((parse_term "a rem abs n"), (parse_term "x:int")), case_hyp2, sufficient4;
        qed by SUBGOAL_THEN (parse_term "&0 <= a rem abs n") MP_TAC, case_hyp2, first, second;
      qed by ONCE_REWRITE_TAC [GSYM INT_COPRIME_LREM; GSYM INT_JACOBI_REM], case_hyp2, sufficient3;
    qed by ONCE_REWRITE_TAC [GSYM INT_JACOBI_RABS; GSYM INT_COPRIME_RABS], case_hyp2, sufficient2;
  qed by ASM_REWRITE_TAC [INT_JACOBI_0], case_hyp2, sufficient;
end;
|miz}));;

let INT_JACOBI_MINUS1 = Miz3_inline.prove
 (`!n. ~(&2 divides n)
       ==> int_jacobi(--(&1),n) =
           if (abs n == &1) (mod &4) then &1 else -- &1`,
  ("@binding:Library/jacobi.ml:956:4:INT_JACOBI_MINUS1:0", {miz|!(n:int). (~(&2 divides n)
==> int_jacobi (-- &1,n) =
    (if (abs n == &1) (mod &4) then &1 else -- &1))
proof
  forall n.
      ~(&2 divides abs n)
      ==> int_jacobi (-- &1,abs n) =
          (if (abs n == &1) (mod &4) then &1 else -- &1) [sufficient]
  proof
    forall n.
        ~(2 divides n)
        ==> int_jacobi (-- &1,&n) =
            (if (n == 1) (mod 4) then &1 else -- &1) [sufficient2]
    proof
      forall n. ODD n ==> int_jacobi (-- &1,&n) = jacobi (n - 1,n) [sufficient3]
      proof
        let n be num;
        cases;
        suppose n = 0 [case_hyp];
        qed by ASM_REWRITE_TAC [ODD], case_hyp;
        suppose ~(n = 0) [case_hyp2];
          assume ODD n [hyp];
          int_jacobi (-- &1,&n) = int_jacobi (&n - &1,&n) /\
          int_jacobi (&n - &1,&n) = jacobi (n - 1,n) [sufficient4]
          proof
            thus int_jacobi (-- &1,&n) = int_jacobi (&n - &1,&n)
            proof
              (-- (&1 :int) == &n - (&1 :int)) (mod &n) [sufficient5] by CONV_TAC INTEGER_RULE, case_hyp2, hyp;
            qed by MATCH_MP_TAC INT_JACOBI_CONG, sufficient5;
            thus int_jacobi (&n - &1,&n) = jacobi (n - 1,n) by ASM_SIMP_TAC [INT_OF_NUM_EQ; INT_OF_NUM_SUB; LE_1; INT_JACOBI_NUMS], case_hyp2;
          end;
        qed by TRANS_TAC EQ_TRANS (parse_term "int_jacobi(&n - &1,&n)"), case_hyp2, hyp, sufficient4;
      end;
    qed by SIMP_TAC [DIVIDES_2; NOT_EVEN; GSYM JACOBI_MINUS1_CASES], sufficient3;
  qed by REWRITE_TAC [GSYM INT_FORALL_ABS; GSYM num_divides; GSYM num_congruent], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM INT_JACOBI_RABS; GSYM INT_DIVIDES_RABS], sufficient;
|miz}));;

let INT_JACOBI_OF_2 = Miz3_inline.prove
 (`!n. int_jacobi(&2,n) =
       if &2 divides n then &0
       else if (abs n == &1) (mod &8) \/ (abs n == &7) (mod &8) then &1
       else --(&1)`,
  ("@binding:Library/jacobi.ml:969:4:INT_JACOBI_OF_2:0", {miz|!(n:int). (int_jacobi (&2,n) =
(if &2 divides n
 then &0
 else if (abs n == &1) (mod &8) \/ (abs n == &7) (mod &8)
      then &1
      else -- &1))
proof
  forall n. int_jacobi (&2,&n) = jacobi (2,n) [sufficient3] by (SIMP_TAC [INT_JACOBI_NUMS] THEN CONV_TAC NUM_REDUCE_CONV);
  forall n.
      int_jacobi (&2,&n) =
      (if 2 divides n
       then &0
       else if (n == 1) (mod 8) \/ (n == 7) (mod 8) then &1 else -- &1) [sufficient2] by REWRITE_TAC [DIVIDES_2; GSYM JACOBI_OF_2_CASES], sufficient3;
  forall n.
      int_jacobi (&2,abs n) =
      (if &2 divides abs n
       then &0
       else if (abs n == &1) (mod &8) \/ (abs n == &7) (mod &8)
            then &1
            else -- &1) [sufficient] by REWRITE_TAC [GSYM INT_FORALL_ABS; GSYM num_divides; GSYM num_congruent], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM INT_JACOBI_RABS; GSYM INT_DIVIDES_RABS], sufficient;
|miz}));;

let INT_JACOBI_LNEG = Miz3_inline.prove
 (`!n. ~(&2 divides n)
       ==> int_jacobi(--a,n) =
           if (abs n == &1) (mod &4) then int_jacobi(a,n)
           else --(int_jacobi(a,n))`,
  ("@binding:Library/jacobi.ml:979:4:INT_JACOBI_LNEG:0", {miz|parameter a be int;
!(n:int). (~(&2 divides n)
==> int_jacobi (--a,n) =
    (if (abs n == &1) (mod &4)
     then int_jacobi (a,n)
     else --int_jacobi (a,n)))
proof
  let n be int;
  assume ~(&2 divides n) [hyp];
  int_jacobi (-- &1 * a,n) =
  (if (abs n == &1) (mod &4)
   then int_jacobi (a,n)
   else -- &1 * int_jacobi (a,n)) [sufficient]
  proof
    (if (abs n == &1) (mod &4) then &1 else -- &1) * int_jacobi (a,n) =
    (if (abs n == &1) (mod &4)
     then int_jacobi (a,n)
     else -- &1 * int_jacobi (a,n)) [sufficient2]
    proof
      now [first]
        assume (abs n == &1) (mod &4) [hyp2];
        thus &1 * int_jacobi (a,n) =
        (if true then int_jacobi (a,n) else -- &1 * int_jacobi (a,n)) by (ASM_REWRITE_TAC [] THEN INT_ARITH_TAC), hyp, hyp2;
      end;
      -- &1 * int_jacobi (a,n) =
      (if false then int_jacobi (a,n) else -- &1 * int_jacobi (a,n)) [second] by ASM_REWRITE_TAC [];
    qed by COND_CASES_TAC, hyp, first, second;
  qed by ASM_SIMP_TAC [INT_JACOBI_LMUL; INT_JACOBI_MINUS1], hyp, sufficient2;
qed by ONCE_REWRITE_TAC [INT_NEG_MINUS1], hyp, sufficient;
|miz}));;

let INT_JACOBI_SQUARED = Miz3_inline.prove
 (`(!a n. int_jacobi(a pow 2,n) =
          if coprime(a,n) /\ ~(n = &0) then &1 else &0) /\
   (!a n. int_jacobi(a,n pow 2) =
          if coprime(a,n) /\ ~(n = &0) then &1 else &0)`,
  ("@binding:Library/jacobi.ml:988:4:INT_JACOBI_SQUARED:0", {miz|(forall a n.
     int_jacobi (a pow 2,n) =
     (if coprime (a,n) /\ ~(n = &0) then &1 else &0)) /\
(forall a n.
     int_jacobi (a,n pow 2) =
     (if coprime (a,n) /\ ~(n = &0) then &1 else &0))
proof
  (forall a n.
       (if n = &0 then &0 else int_jacobi (a,n) pow 2) =
       (if coprime (a,n) /\ ~(n = &0) then &1 else &0)) /\
  (forall a n.
       int_jacobi (a,n) pow 2 =
       (if coprime (a,n) /\ ~(n = &0) then &1 else &0)) [sufficient]
  proof
    now [first]
      let a n be int;
      thus (if n = &0 then &0 else int_jacobi (a,n) pow 2) =
      (if coprime (a,n) /\ ~(n = &0) then &1 else &0)
      proof
        cases;
        suppose n = &0 [case_hyp];
        qed by ASM_REWRITE_TAC [INT_JACOBI_EQ_0; INT_POW_EQ_0], case_hyp;
        suppose ~(n = &0) [case_hyp2];
          int_jacobi (a,n) pow 2 = (if coprime (a,n) then &1 else &0) [sufficient2]
          proof
            cases;
            suppose coprime (a,n) [case_hyp3];
              (int_jacobi (a,n) = -- &1 \/
               int_jacobi (a,n) = &0 \/
               int_jacobi (a,n) = &1) /\
              ~(int_jacobi (a,n) = &0) [sufficient4] by (REWRITE_TAC [INT_JACOBI_CASES] THEN ASM_REWRITE_TAC [INT_JACOBI_EQ_0]), case_hyp2, case_hyp3;
              int_jacobi (a,n) pow 2 = &1 [sufficient3] by MATCH_MP_TAC
                (INT_RING
                   (parse_term
                      "(x:int = -- &1 \\/ x = &0 \\/ x = &1) /\\ ~(x = &0) ==> x pow 2 = &1")), case_hyp2, case_hyp3, sufficient4;
            qed by ASM_REWRITE_TAC [INT_JACOBI_EQ_0; INT_POW_EQ_0], case_hyp2, case_hyp3, sufficient3;
            suppose ~coprime (a,n) [case_hyp4];
            qed by (ASM_REWRITE_TAC [INT_JACOBI_EQ_0; INT_POW_EQ_0] THEN CONV_TAC NUM_REDUCE_CONV), case_hyp2, case_hyp4;
          end;
        qed by ASM_REWRITE_TAC [INT_JACOBI_EQ_0; INT_POW_EQ_0], case_hyp2, sufficient2;
      end;
    end;
    now [second]
      let a n be int;
      thus int_jacobi (a,n) pow 2 =
      (if coprime (a,n) /\ ~(n = &0) then &1 else &0)
      proof
        cases;
        suppose n = &0 [case_hyp5];
          ~(2 = 0) [sufficient5] by CONV_TAC NUM_REDUCE_CONV, case_hyp5;
        qed by ASM_REWRITE_TAC [INT_JACOBI_EQ_0; INT_POW_EQ_0], case_hyp5, sufficient5;
        suppose ~(n = &0) [case_hyp6];
          int_jacobi (a,n) pow 2 = (if coprime (a,n) then &1 else &0) [sufficient6]
          proof
            cases;
            suppose coprime (a,n) [case_hyp7];
              (int_jacobi (a,n) = -- &1 \/
               int_jacobi (a,n) = &0 \/
               int_jacobi (a,n) = &1) /\
              ~(int_jacobi (a,n) = &0) [sufficient8] by (REWRITE_TAC [INT_JACOBI_CASES] THEN ASM_REWRITE_TAC [INT_JACOBI_EQ_0]), case_hyp6, case_hyp7;
              int_jacobi (a,n) pow 2 = &1 [sufficient7] by MATCH_MP_TAC
                (INT_RING
                   (parse_term
                      "(x:int = -- &1 \\/ x = &0 \\/ x = &1) /\\ ~(x = &0) ==> x pow 2 = &1")), case_hyp6, case_hyp7, sufficient8;
            qed by ASM_REWRITE_TAC [INT_JACOBI_EQ_0; INT_POW_EQ_0], case_hyp6, case_hyp7, sufficient7;
            suppose ~coprime (a,n) [case_hyp8];
            qed by (ASM_REWRITE_TAC [INT_JACOBI_EQ_0; INT_POW_EQ_0] THEN CONV_TAC NUM_REDUCE_CONV), case_hyp6, case_hyp8;
          end;
        qed by ASM_REWRITE_TAC [INT_JACOBI_EQ_0; INT_POW_EQ_0], case_hyp6, sufficient6;
      end;
    end;
  qed by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [INT_JACOBI_LPOW; INT_JACOBI_RPOW], sufficient;
|miz}));;

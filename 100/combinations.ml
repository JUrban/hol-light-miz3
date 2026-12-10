(* ========================================================================= *)
(* Binomial coefficients and relation to number of combinations.             *)
(* ========================================================================= *)

needs "Library/binomial.ml";;

(* ------------------------------------------------------------------------- *)
(* The theorem is really proved in that library file; reformulate it a bit.  *)
(* ------------------------------------------------------------------------- *)

let NUMBER_OF_COMBINATIONS = Miz3_inline.prove
 (`!n m s:A->bool.
        s HAS_SIZE n
        ==> {t | t SUBSET s /\ t HAS_SIZE m} HAS_SIZE binom(n,m)`,
  ("@binding:100/combinations.ml:11:4:NUMBER_OF_COMBINATIONS:0", {miz|!(n:num) (m:num) (s:A->bool).
    (s:A->bool) HAS_SIZE (n:num)
    ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                       (t:A->bool) HAS_SIZE (m:num)} HAS_SIZE
        (binom:num#num->num) ((n:num),(m:num)) [1] by MATCH_ACCEPT_TAC HAS_SIZE_RESTRICTED_POWERSET;
|miz}));;

let NUMBER_OF_COMBINATIONS_EXPLICIT = Miz3_inline.prove
 (`!n m s:A->bool.
        s HAS_SIZE n
        ==> {t | t SUBSET s /\ t HAS_SIZE m} HAS_SIZE
            (if n < m then 0 else FACT(n) DIV (FACT(m) * FACT(n - m)))`,
  ("@binding:100/combinations.ml:17:4:NUMBER_OF_COMBINATIONS_EXPLICIT:0", {miz|!(n:num) (m:num) (s:A->bool).
    (s:A->bool) HAS_SIZE (n:num)
    ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                       (t:A->bool) HAS_SIZE (m:num)} HAS_SIZE
        (if (n:num) < (m:num)
         then 0
         else (FACT:num->num) (n:num) DIV
              ((FACT:num->num) (m:num) *
               (FACT:num->num) ((n:num) - (m:num)))) [1]
proof
  !(s:A->bool) (n:num) (m:num).
      (s:A->bool) HAS_SIZE (n:num)
      ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                         (t:A->bool) HAS_SIZE (m:num)} HAS_SIZE
          (if (n:num) < (m:num)
           then 0
           else (FACT:num->num) (n:num) DIV
                ((FACT:num->num) (m:num) *
                 (FACT:num->num) ((n:num) - (m:num)))) [2]
  proof
    let s be A->bool;
    let n m be num;
    ((((==>) :bool->bool->bool)
    ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
       (\(v :A->bool).
        (((?) :((A->bool)->bool)->bool)
         (\(t :A->bool).
          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
               (s :A->bool)))
             ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
              (m :num)))) (t :A->bool)))))))
     ((binom :num#num->num)
      ((((,) :num->num->num#num) (n :num)) (m :num)))))
    ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
      (\(v :A->bool).
       (((?) :((A->bool)->bool)->bool)
        (\(t :A->bool).
         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
           ((((/\) :bool->bool->bool)
             ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
              (s :A->bool)))
            ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
             (m :num)))) (t :A->bool)))))))
    ((((COND :bool->num->num->num)
       ((((<) :num->num->bool) (n :num)) (m :num)))
      ((NUMERAL :num->num) (_0 :num)))
     ((((DIV) :num->num->num) ((FACT :num->num) (n :num)))
      ((((*) :num->num->num) ((FACT :num->num) (m :num)))
       ((FACT :num->num) ((((-) :num->num->num) (n :num)) (m :num)))))))) [3]
      by REWRITE_TAC [GSYM NOT_LE; COND_SWAP; BINOM; MULT_AC];
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "m:num")))
     (MATCH_MP NUMBER_OF_COMBINATIONS))),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

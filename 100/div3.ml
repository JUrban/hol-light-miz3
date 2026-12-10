(* ========================================================================= *)
(* #85: divisibility by 3 rule                                               *)
(* ========================================================================= *)

needs "Library/prime.ml";;
needs "Library/pocklington.ml";;

let EXP_10_CONG_3 = Miz3_inline.prove
 (`!n. (10 EXP n == 1) (mod 3)`,
  ("@binding:100/div3.ml:8:4:EXP_10_CONG_3:0", {miz|!(n:num). (10 EXP (n:num) == 1) ((num_mod:num->num->num->bool) 3) [1]
proof
  (10 EXP 0 == 1) ((num_mod:num->num->num->bool) 3) [2]
    by REWRITE_TAC [EXP; CONG_REFL];
  !(n:num).
      (10 EXP (n:num) == 1) ((num_mod:num->num->num->bool) 3)
      ==> (10 EXP (SUC:num->num) (n:num) == 1)
          ((num_mod:num->num->num->bool) 3) [3]
  proof
    let n be num;
    assume (10 EXP (n:num) == 1) ((num_mod:num->num->num->bool) 3) [4];
    (10 * 10 EXP (n:num) == 10 * 1) ((num_mod:num->num->num->bool) 3) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [CONG_MULT; CONG_REFL]),4;
    10 MOD 3 = 1 MOD 3 [6]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUM_REDUCE_CONV),4;
    (10 * 1 == 1) ((num_mod:num->num->num->bool) 3) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [CONG; ARITH]),4,6;
    (10 * 10 EXP (n:num) == 10 * 1) ((num_mod:num->num->num->bool) 3) /\
    (10 * 1 == 1) ((num_mod:num->num->num->bool) 3) [8]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,5,7;
    ?(y:num).
        (10 * 10 EXP (n:num) == (y:num))
        ((num_mod:num->num->num->bool) 3) /\
        ((y:num) == 1) ((num_mod:num->num->num->bool) 3) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "10 * 1")),4,8;
    (10 * 10 EXP (n:num) == 1) ((num_mod:num->num->num->bool) 3) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC CONG_TRANS),4,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP; CONG_REFL]),4,10;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let SUM_CONG_3 = Miz3_inline.prove
 (`!d n. (nsum(0..n) (\i. 10 EXP i * d(i)) == nsum(0..n) (\i. d i)) (mod 3)`,
  ("@binding:100/div3.ml:15:4:SUM_CONG_3:0", {miz|!(d:num->num) (n:num).
    ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
     (\(i:num). 10 EXP (i:num) * (d:num->num) (i:num)) ==
     (nsum:(num->bool)->(num->num)->num) (0..(n:num))
     (\(i:num). (d:num->num) (i:num)))
    ((num_mod:num->num->num->bool) 3) [1]
proof
  let d be num->num;
  (10 EXP 0 * (d:num->num) 0 == (d:num->num) 0)
  ((num_mod:num->num->num->bool) 3) [2]
    by REWRITE_TAC [EXP; MULT_CLAUSES; CONG_REFL];
  ((nsum:(num->bool)->(num->num)->num) (0..0)
   (\(i:num). 10 EXP (i:num) * (d:num->num) (i:num)) ==
   (nsum:(num->bool)->(num->num)->num) (0..0)
   (\(i:num). (d:num->num) (i:num)))
  ((num_mod:num->num->num->bool) 3) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),2;
  !(n:num).
      ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
       (\(i:num). 10 EXP (i:num) * (d:num->num) (i:num)) ==
       (nsum:(num->bool)->(num->num)->num) (0..(n:num))
       (\(i:num). (d:num->num) (i:num)))
      ((num_mod:num->num->num->bool) 3)
      ==> ((nsum:(num->bool)->(num->num)->num)
           (0..(SUC:num->num) (n:num))
           (\(i:num). 10 EXP (i:num) * (d:num->num) (i:num)) ==
           (nsum:(num->bool)->(num->num)->num)
           (0..(SUC:num->num) (n:num))
           (\(i:num). (d:num->num) (i:num)))
          ((num_mod:num->num->num->bool) 3) [4]
  proof
    let n be num;
    assume ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
            (\(i:num). 10 EXP (i:num) * (d:num->num) (i:num)) ==
            (nsum:(num->bool)->(num->num)->num) (0..(n:num))
            (\(i:num). (d:num->num) (i:num)))
           ((num_mod:num->num->num->bool) 3) [5];
    (10 EXP (SUC:num->num) (n:num) == 1)
    ((num_mod:num->num->num->bool) 3) /\
    ((d:num->num) ((SUC:num->num) (n:num)) ==
     (d:num->num) ((SUC:num->num) (n:num)))
    ((num_mod:num->num->num->bool) 3) [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [CONG_REFL; EXP_10_CONG_3]),5;
    (10 EXP (SUC:num->num) (n:num) *
     (d:num->num) ((SUC:num->num) (n:num)) ==
     1 * (d:num->num) ((SUC:num->num) (n:num)))
    ((num_mod:num->num->num->bool) 3) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC CONG_MULT),5,6;
    (10 EXP (SUC:num->num) (n:num) *
     (d:num->num) ((SUC:num->num) (n:num)) ==
     (d:num->num) ((SUC:num->num) (n:num)))
    ((num_mod:num->num->num->bool) 3) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [ARITH_RULE (parse_term "d = 1 * d")]),5,7;
    ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
     (\(i:num). 10 EXP (i:num) * (d:num->num) (i:num)) ==
     (nsum:(num->bool)->(num->num)->num) (0..(n:num))
     (\(i:num). (d:num->num) (i:num)))
    ((num_mod:num->num->num->bool) 3) /\
    (10 EXP (SUC:num->num) (n:num) *
     (d:num->num) ((SUC:num->num) (n:num)) ==
     (d:num->num) ((SUC:num->num) (n:num)))
    ((num_mod:num->num->num->bool) 3) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),5,8;
    ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
     (\(i:num). 10 EXP (i:num) * (d:num->num) (i:num)) +
     10 EXP (SUC:num->num) (n:num) *
     (d:num->num) ((SUC:num->num) (n:num)) ==
     (nsum:(num->bool)->(num->num)->num) (0..(n:num))
     (\(i:num). (d:num->num) (i:num)) +
     (d:num->num) ((SUC:num->num) (n:num)))
    ((num_mod:num->num->num->bool) 3) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC CONG_ADD),5,9;
    ((if 0 <= (SUC:num->num) (n:num)
      then (nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num). 10 EXP (i:num) * (d:num->num) (i:num)) +
           10 EXP (SUC:num->num) (n:num) *
           (d:num->num) ((SUC:num->num) (n:num))
      else (nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num). 10 EXP (i:num) * (d:num->num) (i:num))) ==
     (if 0 <= (SUC:num->num) (n:num)
      then (nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num). (d:num->num) (i:num)) +
           (d:num->num) ((SUC:num->num) (n:num))
      else (nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num). (d:num->num) (i:num))))
    ((num_mod:num->num->num->bool) 3) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE_0]),5,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),5,11;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let DIVISIBILITY_BY_3 = Miz3_inline.prove
 (`3 divides (nsum(0..n) (\i. 10 EXP i * d(i))) <=>
   3 divides (nsum(0..n) (\i. d i))`,
  ("@binding:100/div3.ml:24:4:DIVISIBILITY_BY_3:0", {miz|parameter n be num;
parameter d be num->num;
(num_divides:num->num->bool) 3
((nsum:(num->bool)->(num->num)->num) (0..(n:num))
(\(i:num). 10 EXP (i:num) * (d:num->num) (i:num))) =
(num_divides:num->num->bool) 3
((nsum:(num->bool)->(num->num)->num) (0..(n:num))
(\(i:num). (d:num->num) (i:num))) [1]
proof
  ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
   (\(i:num). 10 EXP (i:num) * (d:num->num) (i:num)) ==
   (nsum:(num->bool)->(num->num)->num) (0..(n:num))
   (\(i:num). (d:num->num) (i:num)))
  ((num_mod:num->num->num->bool) 3) [2] by REWRITE_TAC [SUM_CONG_3];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC CONG_DIVIDES),2;
|miz}));;

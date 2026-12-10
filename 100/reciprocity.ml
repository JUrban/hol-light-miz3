(* ========================================================================= *)
(* Quadratic reciprocity.                                                    *)
(* ========================================================================= *)

needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/products.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Misc. lemmas.                                                             *)
(* ------------------------------------------------------------------------- *)

let IN_NUMSEG_1 = Miz3_inline.prove
 (`!p i. i IN 1..p - 1 <=> 0 < i /\ i < p`,
  ("@binding:100/reciprocity.ml:15:4:IN_NUMSEG_1:0", {miz|!(p:num) (i:num).
    ((i:num) IN 1..(p:num) - 1) = (0 < (i:num) /\ (i:num) < (p:num)) [1]
proof
  !(p:num) (i:num).
      (1 <= (i:num) /\ (i:num) <= (p:num) - 1) =
      (0 < (i:num) /\ (i:num) < (p:num)) [2] by ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_NUMSEG]),2;
|miz}));;

let EVEN_DIV = Miz3_inline.prove
 (`!n. EVEN n <=> n = 2 * (n DIV 2)`,
  ("@binding:100/reciprocity.ml:19:4:EVEN_DIV:0", {miz|!(n:num). (EVEN:num->bool) (n:num) = (n:num) = 2 * (n:num) DIV 2 [1]
proof
  let n be num;
  (n:num) = (n:num) DIV 2 * 2 + (n:num) MOD 2 /\ (n:num) MOD 2 < 2
  ==> ((n:num) MOD 2 = 0) = (n:num) = 2 * (n:num) DIV 2 [2] by ARITH_TAC;
  ((n:num) MOD 2 = 0) = (n:num) = 2 * (n:num) DIV 2 [3] by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (SPEC (parse_term "n:num")
     (MATCH_MP DIVISION (ARITH_RULE (parse_term "~(2 = 0)"))))),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EVEN_MOD]),3;
|miz}));;

let CONG_MINUS1_SQUARE = Miz3_inline.prove
 (`2 <= p ==> ((p - 1) * (p - 1) == 1) (mod p)`,
  ("@binding:100/reciprocity.ml:25:4:CONG_MINUS1_SQUARE:0", {miz|parameter p be num;
2 <= (p:num)
==> (((p:num) - 1) * ((p:num) - 1) == 1)
    ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  !(d:num).
      (p:num) = 2 + (d:num)
      ==> (((2 + (d:num)) - 1) * ((2 + (d:num)) - 1) == 1)
          ((num_mod:num->num->num->bool) (2 + (d:num))) [2]
  proof
    let d be num;
    assume (p:num) = 2 + (d:num) [3];
    ((d:num) + 1) * ((d:num) + 1) + (2 + (d:num)) * 0 =
    1 + (2 + (d:num)) * (d:num) [4]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),3;
    ?(q1:num) (q2:num).
        ((d:num) + 1) * ((d:num) + 1) + (2 + (d:num)) * (q1:num) =
        1 + (2 + (d:num)) * (q2:num) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC [parse_term "0"; parse_term "d:num"]),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [cong; nat_mod; ARITH_RULE (parse_term "(2 + x) - 1 = x + 1")]),3,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM]),2;
|miz}));;

let CONG_EXP_MINUS1 = Miz3_inline.prove
 (`!p n. 2 <= p ==> ((p - 1) EXP n == if EVEN n then 1 else p - 1) (mod p)`,
  ("@binding:100/reciprocity.ml:31:4:CONG_EXP_MINUS1:0", {miz|!(p:num) (n:num).
    2 <= (p:num)
    ==> (((p:num) - 1) EXP (n:num) ==
         (if (EVEN:num->bool) (n:num) then 1 else (p:num) - 1))
        ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  !(p:num).
      2 <= (p:num)
      ==> (!(n:num).
               (((p:num) - 1) EXP (n:num) ==
                (if (EVEN:num->bool) (n:num) then 1 else (p:num) - 1))
               ((num_mod:num->num->num->bool) (p:num))) [2]
  proof
    let p be num;
    2 <= (p:num)
    ==> (!(n:num).
             (((p:num) - 1) EXP (n:num) ==
              (if (EVEN:num->bool) (n:num) then 1 else (p:num) - 1))
             ((num_mod:num->num->num->bool) (p:num))) [3]
    proof
      assume 2 <= (p:num) [4];
      (((p:num) - 1) EXP 0 ==
       (if (EVEN:num->bool) 0 then 1 else (p:num) - 1))
      ((num_mod:num->num->num->bool) (p:num)) [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [EXP; ARITH; CONG_REFL]),4;
      !(n:num).
          (((p:num) - 1) EXP (n:num) ==
           (if (EVEN:num->bool) (n:num) then 1 else (p:num) - 1))
          ((num_mod:num->num->num->bool) (p:num))
          ==> (((p:num) - 1) EXP (SUC:num->num) (n:num) ==
               (if (EVEN:num->bool) ((SUC:num->num) (n:num))
                then 1
                else (p:num) - 1))
              ((num_mod:num->num->num->bool) (p:num)) [6]
      proof
        let n be num;
        assume (((p:num) - 1) EXP (n:num) ==
                (if (EVEN:num->bool) (n:num) then 1 else (p:num) - 1))
               ((num_mod:num->num->num->bool) (p:num)) [7];
        (EVEN:num->bool) (n:num)
        ==> (((p:num) - 1) *
             (if (EVEN:num->bool) (n:num) then 1 else (p:num) - 1) ==
             (if ~(EVEN:num->bool) (n:num) then 1 else (p:num) - 1))
            ((num_mod:num->num->num->bool) (p:num)) [8]
        proof
          assume (EVEN:num->bool) (n:num) [9];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [MULT_CLAUSES; CONG_REFL; CONG_MINUS1_SQUARE]),4,7,9;
        ~(EVEN:num->bool) (n:num)
        ==> (((p:num) - 1) *
             (if (EVEN:num->bool) (n:num) then 1 else (p:num) - 1) ==
             (if ~(EVEN:num->bool) (n:num) then 1 else (p:num) - 1))
            ((num_mod:num->num->num->bool) (p:num)) [10]
        proof
          assume ~(EVEN:num->bool) (n:num) [11];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [MULT_CLAUSES; CONG_REFL; CONG_MINUS1_SQUARE]),4,7,11;
        (((p:num) - 1) *
         (if (EVEN:num->bool) (n:num) then 1 else (p:num) - 1) ==
         (if ~(EVEN:num->bool) (n:num) then 1 else (p:num) - 1))
        ((num_mod:num->num->num->bool) (p:num)) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "EVEN n")),4,7,8,10;
        (((p:num) - 1) * ((p:num) - 1) EXP (n:num) ==
         ((p:num) - 1) *
         (if (EVEN:num->bool) (n:num) then 1 else (p:num) - 1))
        ((num_mod:num->num->num->bool) (p:num)) /\
        (((p:num) - 1) *
         (if (EVEN:num->bool) (n:num) then 1 else (p:num) - 1) ==
         (if (EVEN:num->bool) ((SUC:num->num) (n:num))
          then 1
          else (p:num) - 1))
        ((num_mod:num->num->num->bool) (p:num)) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [CONG_MULT; CONG_REFL; EVEN]),4,7,12;
        ?(y:num).
            (((p:num) - 1) * ((p:num) - 1) EXP (n:num) == (y:num))
            ((num_mod:num->num->num->bool) (p:num)) /\
            ((y:num) ==
             (if (EVEN:num->bool) ((SUC:num->num) (n:num))
              then 1
              else (p:num) - 1))
            ((num_mod:num->num->num->bool) (p:num)) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "(p - 1) * (if EVEN n then 1 else p - 1)")),4,7,13;
        (((p:num) - 1) * ((p:num) - 1) EXP (n:num) ==
         (if (EVEN:num->bool) ((SUC:num->num) (n:num))
          then 1
          else (p:num) - 1))
        ((num_mod:num->num->num->bool) (p:num)) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CONG_TRANS),4,7,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXP; ARITH; CONG_REFL]),4,7,15;
    qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,5,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let NOT_CONG_MINUS1 = Miz3_inline.prove
 (`!p. 3 <= p ==> ~(p - 1 == 1) (mod p)`,
  ("@binding:100/reciprocity.ml:41:4:NOT_CONG_MINUS1:0", {miz|!(p:num).
    3 <= (p:num)
    ==> ~((p:num) - 1 == 1) ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  !(p:num).
      ((p:num) - 1 == 1) ((num_mod:num->num->num->bool) (p:num))
      ==> 3 <= (p:num)
      ==> (F:bool) [2]
  proof
    let p be num;
    assume ((p:num) - 1 == 1) ((num_mod:num->num->num->bool) (p:num)) [3];
    assume 3 <= (p:num) [4];
    ((p:num) - 1 == 0 + 1) ((num_mod:num->num->num->bool) (p:num)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [ADD_CLAUSES]),4,3;
    (0 == (p:num)) ((num_mod:num->num->num->bool) (p:num)) /\
    (1 == 1) ((num_mod:num->num->num->bool) (p:num)) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [CONG_0; CONG_SYM; DIVIDES_REFL; CONG_REFL]),4,3;
    (0 + 1 == (p:num) + 1) ((num_mod:num->num->num->bool) (p:num)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CONG_ADD),4,3,6;
    ((p:num) - 1 == 0 + 1) ((num_mod:num->num->num->bool) (p:num)) /\
    (0 + 1 == (p:num) + 1) ((num_mod:num->num->num->bool) (p:num)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,5,7;
    ?(y:num).
        ((p:num) - 1 == (y:num))
        ((num_mod:num->num->num->bool) (p:num)) /\
        ((y:num) == (p:num) + 1)
        ((num_mod:num->num->num->bool) (p:num)) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "0 + 1")),4,3,8;
    ((p:num) - 1 == (p:num) + 1)
    ((num_mod:num->num->num->bool) (p:num)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CONG_TRANS),4,3,9;
    ((p:num) - 1 + 0 == (p:num) - 1 + 2)
    ((num_mod:num->num->num->bool) (p:num)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [ADD_CLAUSES; ARITH_RULE (parse_term "3 <= p ==> (p - 1) + 2 = p + 1")]),4,3,10;
    ((p:num) - 1 + 2 == (p:num) - 1 + 0)
    ((num_mod:num->num->num->bool) (p:num)) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [CONG_SYM]),4,3,11;
    ?(a:num).
        ((a:num) + 2 == (a:num) + 0)
        ((num_mod:num->num->num->bool) (p:num)) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "p - 1")),4,3,12;
    (2 == 0) ((num_mod:num->num->num->bool) (p:num)) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CONG_ADD_LCANCEL),4,3,13;
    (p:num) <= 2 \/ 2 = 0 ==> (F:bool) [15]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),4,3;
    ~(num_divides:num->num->bool) (p:num) 2 [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE))),4,3,15;
    (2 == 0) ((num_mod:num->num->num->bool) (p:num)) ==> (F:bool) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [CONG_0]),4,3,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "(2 == 0) (mod p)") MP_TAC),4,3,14,17;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CONG_COND_LEMMA = Miz3_inline.prove
 (`!p x y. 3 <= p /\
           ((if x then 1 else p - 1) == (if y then 1 else p - 1)) (mod p)
           ==> (x <=> y)`,
  ("@binding:100/reciprocity.ml:54:4:CONG_COND_LEMMA:0", {miz|!(p:num) (x:bool) (y:bool).
    3 <= (p:num) /\
    ((if (x:bool) then 1 else (p:num) - 1) ==
     (if (y:bool) then 1 else (p:num) - 1))
    ((num_mod:num->num->num->bool) (p:num))
    ==> (x:bool) = (y:bool) [1]
proof
  let p be num;
  let x y be bool;
  ~(y:bool)
  ==> (x:bool)
  ==> ~(3 <= (p:num) /\
        (1 == (p:num) - 1) ((num_mod:num->num->num->bool) (p:num))) [2]
  proof
    assume ~(y:bool) [3];
    assume (x:bool) [4];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [CONG_SYM; NOT_CONG_MINUS1]),4,3;
  (y:bool)
  ==> ~(x:bool)
  ==> ~(3 <= (p:num) /\
        ((p:num) - 1 == 1) ((num_mod:num->num->num->bool) (p:num))) [5]
  proof
    assume (y:bool) [6];
    assume ~(x:bool) [7];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [CONG_SYM; NOT_CONG_MINUS1]),7,6;
qed
  by MIZ3_HOL_BRANCHES [] 2 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),2,5;
|miz}));;

let FINITE_SUBCROSS = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
       FINITE s /\ FINITE t ==> FINITE {x,y | x IN s /\ y IN t /\ P x y}`,
  ("@binding:100/reciprocity.ml:61:4:FINITE_SUBCROSS:0", {miz|parameter P be A->B->bool;
!(s:A->bool) (t:B->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (FINITE:(B->bool)->bool) (t:B->bool)
    ==> (FINITE:(A#B->bool)->bool)
        {(x:A),(y:B) | (x:A) IN (s:A->bool) /\
                       (y:B) IN (t:B->bool) /\
                       (P:A->B->bool) (x:A) (y:B)} [1]
proof
  !(s:A->bool) (t:B->bool).
      (FINITE:(B->bool)->bool) (t:B->bool)
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (FINITE:(A#B->bool)->bool)
          {(x:A),(y:B) | (x:A) IN (s:A->bool) /\
                         (y:B) IN (t:B->bool) /\
                         (P:A->B->bool) (x:A) (y:B)} [2]
  proof
    let s be A->bool;
    let t be B->bool;
    assume (FINITE:(B->bool)->bool) (t:B->bool) [3];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [4];
    (FINITE:(A#B->bool)->bool) ((s:A->bool) CROSS (t:B->bool)) /\
    {(x:A),(y:B) | (x:A) IN (s:A->bool) /\
                   (y:B) IN (t:B->bool) /\
                   (P:A->B->bool) (x:A) (y:B)} SUBSET
    (s:A->bool) CROSS (t:B->bool) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [FINITE_CROSS; SUBSET; IN_CROSS; FORALL_PAIR_THM; IN_ELIM_PAIR_THM]),4,3;
    ?(t':A#B->bool).
        (FINITE:(A#B->bool)->bool) (t':A#B->bool) /\
        {(x:A),(y:B) | (x:A) IN (s:A->bool) /\
                       (y:B) IN (t:B->bool) /\
                       (P:A->B->bool) (x:A) (y:B)} SUBSET
        (t':A#B->bool) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "(s:A->bool) CROSS (t:B->bool)")),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CARD_SUBCROSS_DETERMINATE = Miz3_inline.prove
 (`FINITE s /\ FINITE t /\ (!x. x IN s /\ p(x) ==> f(x) IN t)
   ==> CARD {(x:A),(y:B) | x IN s /\ y IN t /\ y = f x /\ p x} =
       CARD {x | x IN s /\ p(x)}`,
  ("@binding:100/reciprocity.ml:69:4:CARD_SUBCROSS_DETERMINATE:0", {miz|parameter t be B->bool;
parameter f be A->B;
parameter s p be A->bool;
(FINITE:(A->bool)->bool) (s:A->bool) /\
(FINITE:(B->bool)->bool) (t:B->bool) /\
(!(x:A).
     (x:A) IN (s:A->bool) /\ (p:A->bool) (x:A)
     ==> (f:A->B) (x:A) IN (t:B->bool))
==> (CARD:(A#B->bool)->num)
    {(x:A),(y:B) | (x:A) IN (s:A->bool) /\
                   (y:B) IN (t:B->bool) /\
                   (y:B) = (f:A->B) (x:A) /\
                   (p:A->bool) (x:A)} =
    (CARD:(A->bool)->num)
    {(x:A) | (x:A) IN (s:A->bool) /\ (p:A->bool) (x:A)} [1]
proof
  (!(x:A).
       (x:A) IN (s:A->bool) /\ (p:A->bool) (x:A)
       ==> (f:A->B) (x:A) IN (t:B->bool))
  ==> (FINITE:(B->bool)->bool) (t:B->bool)
  ==> (FINITE:(A->bool)->bool) (s:A->bool)
  ==> (CARD:(A#B->bool)->num)
      {(x:A),(y:B) | (x:A) IN (s:A->bool) /\
                     (y:B) IN (t:B->bool) /\
                     (y:B) = (f:A->B) (x:A) /\
                     (p:A->bool) (x:A)} =
      (CARD:(A->bool)->num)
      {(x:A) | (x:A) IN (s:A->bool) /\ (p:A->bool) (x:A)} [2]
  proof
    assume !(x:A).
               (x:A) IN (s:A->bool) /\ (p:A->bool) (x:A)
               ==> (f:A->B) (x:A) IN (t:B->bool) [3];
    assume (FINITE:(B->bool)->bool) (t:B->bool) [4];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [5];
    !(y:A).
        (y:A) IN (s:A->bool) /\ (p:A->bool) (y:A)
        ==> (?(p1:A) (p2:B).
                 ((p1:A) IN (s:A->bool) /\
                  (p2:B) IN (t:B->bool) /\
                  (p2:B) = (f:A->B) (p1:A) /\
                  (p:A->bool) (p1:A)) /\
                 (p1:A) = (y:A)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),5,4,3;
    ((((/\) :bool->bool->bool)
    (((!) :(A->bool)->bool)
     (\(p1 :A).
      (((!) :(B->bool)->bool)
       (\(p2 :B).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((IN) :A->(A->bool)->bool) (p1 :A)) (s :A->bool)))
           ((((/\) :bool->bool->bool)
             ((((IN) :B->(B->bool)->bool) (p2 :B)) (t :B->bool)))
            ((((/\) :bool->bool->bool)
              ((((=) :B->B->bool) (p2 :B)) ((f :A->B) (p1 :A))))
             ((p :A->bool) (p1 :A))))))
         ((((IN) :A->(A->bool)->bool) (p1 :A))
          ((GSPEC :(A->bool)->A->bool)
           (\(v :A).
            (((?) :(A->bool)->bool)
             (\(x :A).
              ((((SETSPEC :A->bool->A->bool) (v :A))
                ((((/\) :bool->bool->bool)
                  ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                 ((p :A->bool) (x :A)))) (x :A)))))))))))))
    (((!) :(A->bool)->bool)
    (\(y :A).
     ((((==>) :bool->bool->bool)
       ((((IN) :A->(A->bool)->bool) (y :A))
        ((GSPEC :(A->bool)->A->bool)
         (\(v :A).
          (((?) :(A->bool)->bool)
           (\(x :A).
            ((((SETSPEC :A->bool->A->bool) (v :A))
              ((((/\) :bool->bool->bool)
                ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
               ((p :A->bool) (x :A)))) (x :A))))))))
      ((((/\) :bool->bool->bool)
        (((?) :(A->bool)->bool)
         (\(p1 :A).
          (((?) :(B->bool)->bool)
           (\(p2 :B).
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((IN) :A->(A->bool)->bool) (p1 :A)) (s :A->bool)))
               ((((/\) :bool->bool->bool)
                 ((((IN) :B->(B->bool)->bool) (p2 :B)) (t :B->bool)))
                ((((/\) :bool->bool->bool)
                  ((((=) :B->B->bool) (p2 :B)) ((f :A->B) (p1 :A))))
                 ((p :A->bool) (p1 :A))))))
             ((((=) :A->A->bool) (p1 :A)) (y :A))))))))
       (((!) :(A->bool)->bool)
        (\(p1 :A).
         (((!) :(B->bool)->bool)
          (\(p2 :B).
           (((!) :(A->bool)->bool)
            (\(p1' :A).
             (((!) :(B->bool)->bool)
              (\(p2' :B).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (p1 :A))
                        (s :A->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :B->(B->bool)->bool) (p2 :B))
                         (t :B->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((=) :B->B->bool) (p2 :B))
                          ((f :A->B) (p1 :A)))) ((p :A->bool) (p1 :A))))))
                    ((((=) :A->A->bool) (p1 :A)) (y :A))))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (p1' :A))
                       (s :A->bool)))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :B->(B->bool)->bool) (p2' :B))
                        (t :B->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((=) :B->B->bool) (p2' :B))
                         ((f :A->B) (p1' :A))))
                       ((p :A->bool) (p1' :A))))))
                   ((((=) :A->A->bool) (p1' :A)) (y :A)))))
                ((((=) :A#B->A#B->bool)
                  ((((,) :A->B->A#B) (y :A)) (p2 :B)))
                 ((((,) :A->B->A#B) (y :A)) (p2' :B))))))))))))))))) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [IN_ELIM_THM; PAIR_EQ]),5,4,3,6;
    ((((/\) :bool->bool->bool)
      (((!) :(A->bool)->bool)
       (\(p1 :A).
        (((!) :(B->bool)->bool)
         (\(p2 :B).
          ((((==>) :bool->bool->bool)
            ((((IN) :A#B->(A#B->bool)->bool)
              ((((,) :A->B->A#B) (p1 :A)) (p2 :B)))
             ((GSPEC :(A#B->bool)->A#B->bool)
              (\(v :A#B).
               (((?) :(A->bool)->bool)
                (\(x :A).
                 (((?) :(B->bool)->bool)
                  (\(y :B).
                   ((((SETSPEC :A#B->bool->A#B->bool) (v :A#B))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (x :A))
                        (s :A->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :B->(B->bool)->bool) (y :B))
                         (t :B->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((=) :B->B->bool) (y :B))
                          ((f :A->B) (x :A)))) ((p :A->bool) (x :A))))))
                    ((((,) :A->B->A#B) (x :A)) (y :B)))))))))))
           ((((IN) :A->(A->bool)->bool) (p1 :A))
            ((GSPEC :(A->bool)->A->bool)
             (\(v :A).
              (((?) :(A->bool)->bool)
               (\(x :A).
                ((((SETSPEC :A->bool->A->bool) (v :A))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                   ((p :A->bool) (x :A)))) (x :A)))))))))))))
     (((!) :(A->bool)->bool)
      (\(y :A).
       ((((==>) :bool->bool->bool)
         ((((IN) :A->(A->bool)->bool) (y :A))
          ((GSPEC :(A->bool)->A->bool)
           (\(v :A).
            (((?) :(A->bool)->bool)
             (\(x :A).
              ((((SETSPEC :A->bool->A->bool) (v :A))
                ((((/\) :bool->bool->bool)
                  ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                 ((p :A->bool) (x :A)))) (x :A))))))))
        ((((/\) :bool->bool->bool)
          (((?) :(A#B->bool)->bool)
           (\(x :A#B).
            ((((/\) :bool->bool->bool)
              ((((IN) :A#B->(A#B->bool)->bool) (x :A#B))
               ((GSPEC :(A#B->bool)->A#B->bool)
                (\(v :A#B).
                 (((?) :(A->bool)->bool)
                  (\(x :A).
                   (((?) :(B->bool)->bool)
                    (\(y :B).
                     ((((SETSPEC :A#B->bool->A#B->bool) (v :A#B))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :A->(A->bool)->bool) (x :A))
                          (s :A->bool)))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :B->(B->bool)->bool) (y :B))
                           (t :B->bool)))
                         ((((/\) :bool->bool->bool)
                           ((((=) :B->B->bool) (y :B))
                            ((f :A->B) (x :A)))) ((p :A->bool) (x :A))))))
                      ((((,) :A->B->A#B) (x :A)) (y :B)))))))))))
             ((((=) :A->A->bool)
               (((GABS :((A#B->A)->bool)->A#B->A)
                 (\(f :A#B->A).
                  (((!) :(A->bool)->bool)
                   (\(x :A).
                    (((!) :(B->bool)->bool)
                     (\(y :B).
                      (((GEQ :A->A->bool)
                        ((f :A#B->A)
                         ((((,) :A->B->A#B) (x :A)) (y :B)))) (x :A))))))))
                (x :A#B))) (y :A))))))
         (((!) :(A->bool)->bool)
          (\(p1 :A).
           (((!) :(B->bool)->bool)
            (\(p2 :B).
             (((!) :(A->bool)->bool)
              (\(p1' :A).
               (((!) :(B->bool)->bool)
                (\(p2' :B).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :A#B->(A#B->bool)->bool)
                         ((((,) :A->B->A#B) (p1 :A)) (p2 :B)))
                        ((GSPEC :(A#B->bool)->A#B->bool)
                         (\(v :A#B).
                          (((?) :(A->bool)->bool)
                           (\(x :A).
                            (((?) :(B->bool)->bool)
                             (\(y :B).
                              ((((SETSPEC :A#B->bool->A#B->bool)
                                 (v :A#B))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :A->(A->bool)->bool) (x :A))
                                   (s :A->bool)))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :B->(B->bool)->bool) (y :B))
                                    (t :B->bool)))
                                  ((((/\) :bool->bool->bool)
                                    ((((=) :B->B->bool) (y :B))
                                     ((f :A->B) (x :A))))
                                   ((p :A->bool) (x :A))))))
                               ((((,) :A->B->A#B) (x :A)) (y :B)))))))))))
                      ((((=) :A->A->bool) (p1 :A)) (y :A))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A#B->(A#B->bool)->bool)
                        ((((,) :A->B->A#B) (p1' :A)) (p2' :B)))
                       ((GSPEC :(A#B->bool)->A#B->bool)
                        (\(v :A#B).
                         (((?) :(A->bool)->bool)
                          (\(x :A).
                           (((?) :(B->bool)->bool)
                            (\(y :B).
                             ((((SETSPEC :A#B->bool->A#B->bool)
                                (v :A#B))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :A->(A->bool)->bool) (x :A))
                                  (s :A->bool)))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :B->(B->bool)->bool) (y :B))
                                   (t :B->bool)))
                                 ((((/\) :bool->bool->bool)
                                   ((((=) :B->B->bool) (y :B))
                                    ((f :A->B) (x :A))))
                                  ((p :A->bool) (x :A))))))
                              ((((,) :A->B->A#B) (x :A)) (y :B)))))))))))
                     ((((=) :A->A->bool) (p1' :A)) (y :A)))))
                  ((((=) :A#B->A#B->bool)
                    ((((,) :A->B->A#B) (y :A)) (p2 :B)))
                   ((((,) :A->B->A#B) (y :A)) (p2' :B))))))))))))))))) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXISTS_PAIR_THM; IN_ELIM_PAIR_THM]),5,4,3,7;
    ((((/\) :bool->bool->bool)
      ((FINITE :(A#B->bool)->bool)
       ((GSPEC :(A#B->bool)->A#B->bool)
        (\(v :A#B).
         (((?) :(A->bool)->bool)
          (\(x :A).
           (((?) :(B->bool)->bool)
            (\(y :B).
             ((((SETSPEC :A#B->bool->A#B->bool) (v :A#B))
               ((((/\) :bool->bool->bool)
                 ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                ((((/\) :bool->bool->bool)
                  ((((IN) :B->(B->bool)->bool) (y :B)) (t :B->bool)))
                 ((((/\) :bool->bool->bool)
                   ((((=) :B->B->bool) (y :B)) ((f :A->B) (x :A))))
                  ((p :A->bool) (x :A))))))
              ((((,) :A->B->A#B) (x :A)) (y :B)))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(A#B->bool)->bool)
        (\(x :A#B).
         ((((==>) :bool->bool->bool)
           ((((IN) :A#B->(A#B->bool)->bool) (x :A#B))
            ((GSPEC :(A#B->bool)->A#B->bool)
             (\(v :A#B).
              (((?) :(A->bool)->bool)
               (\(x :A).
                (((?) :(B->bool)->bool)
                 (\(y :B).
                  ((((SETSPEC :A#B->bool->A#B->bool) (v :A#B))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (x :A))
                       (s :A->bool)))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :B->(B->bool)->bool) (y :B))
                        (t :B->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((=) :B->B->bool) (y :B)) ((f :A->B) (x :A))))
                       ((p :A->bool) (x :A))))))
                   ((((,) :A->B->A#B) (x :A)) (y :B)))))))))))
          ((((IN) :A->(A->bool)->bool)
            (((GABS :((A#B->A)->bool)->A#B->A)
              (\(f :A#B->A).
               (((!) :(A->bool)->bool)
                (\(x :A).
                 (((!) :(B->bool)->bool)
                  (\(y :B).
                   (((GEQ :A->A->bool)
                     ((f :A#B->A) ((((,) :A->B->A#B) (x :A)) (y :B))))
                    (x :A)))))))) (x :A#B)))
           ((GSPEC :(A->bool)->A->bool)
            (\(v :A).
             (((?) :(A->bool)->bool)
              (\(x :A).
               ((((SETSPEC :A->bool->A->bool) (v :A))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                  ((p :A->bool) (x :A)))) (x :A)))))))))))
      (((!) :(A->bool)->bool)
       (\(y :A).
        ((((==>) :bool->bool->bool)
          ((((IN) :A->(A->bool)->bool) (y :A))
           ((GSPEC :(A->bool)->A->bool)
            (\(v :A).
             (((?) :(A->bool)->bool)
              (\(x :A).
               ((((SETSPEC :A->bool->A->bool) (v :A))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                  ((p :A->bool) (x :A)))) (x :A))))))))
         (((?!) :(A#B->bool)->bool)
          (\(x :A#B).
           ((((/\) :bool->bool->bool)
             ((((IN) :A#B->(A#B->bool)->bool) (x :A#B))
              ((GSPEC :(A#B->bool)->A#B->bool)
               (\(v :A#B).
                (((?) :(A->bool)->bool)
                 (\(x :A).
                  (((?) :(B->bool)->bool)
                   (\(y :B).
                    ((((SETSPEC :A#B->bool->A#B->bool) (v :A#B))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :A->(A->bool)->bool) (x :A))
                         (s :A->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :B->(B->bool)->bool) (y :B))
                          (t :B->bool)))
                        ((((/\) :bool->bool->bool)
                          ((((=) :B->B->bool) (y :B))
                           ((f :A->B) (x :A)))) ((p :A->bool) (x :A))))))
                     ((((,) :A->B->A#B) (x :A)) (y :B)))))))))))
            ((((=) :A->A->bool)
              (((GABS :((A#B->A)->bool)->A#B->A)
                (\(f :A#B->A).
                 (((!) :(A->bool)->bool)
                  (\(x :A).
                   (((!) :(B->bool)->bool)
                    (\(y :B).
                     (((GEQ :A->A->bool)
                       ((f :A#B->A) ((((,) :A->B->A#B) (x :A)) (y :B))))
                      (x :A)))))))) (x :A#B))) (y :A)))))))))) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_SUBCROSS; FORALL_PAIR_THM; EXISTS_UNIQUE_THM]),5,4,3,8;
    (((?) :((A#B->A)->bool)->bool)
     (\(f' :A#B->A).
      ((((/\) :bool->bool->bool)
        ((FINITE :(A#B->bool)->bool)
         ((GSPEC :(A#B->bool)->A#B->bool)
          (\(v :A#B).
           (((?) :(A->bool)->bool)
            (\(x :A).
             (((?) :(B->bool)->bool)
              (\(y :B).
               ((((SETSPEC :A#B->bool->A#B->bool) (v :A#B))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :B->(B->bool)->bool) (y :B)) (t :B->bool)))
                   ((((/\) :bool->bool->bool)
                     ((((=) :B->B->bool) (y :B)) ((f :A->B) (x :A))))
                    ((p :A->bool) (x :A))))))
                ((((,) :A->B->A#B) (x :A)) (y :B)))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(A#B->bool)->bool)
          (\(x :A#B).
           ((((==>) :bool->bool->bool)
             ((((IN) :A#B->(A#B->bool)->bool) (x :A#B))
              ((GSPEC :(A#B->bool)->A#B->bool)
               (\(v :A#B).
                (((?) :(A->bool)->bool)
                 (\(x :A).
                  (((?) :(B->bool)->bool)
                   (\(y :B).
                    ((((SETSPEC :A#B->bool->A#B->bool) (v :A#B))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :A->(A->bool)->bool) (x :A))
                         (s :A->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :B->(B->bool)->bool) (y :B))
                          (t :B->bool)))
                        ((((/\) :bool->bool->bool)
                          ((((=) :B->B->bool) (y :B))
                           ((f :A->B) (x :A)))) ((p :A->bool) (x :A))))))
                     ((((,) :A->B->A#B) (x :A)) (y :B)))))))))))
            ((((IN) :A->(A->bool)->bool) ((f' :A#B->A) (x :A#B)))
             ((GSPEC :(A->bool)->A->bool)
              (\(v :A).
               (((?) :(A->bool)->bool)
                (\(x :A).
                 ((((SETSPEC :A->bool->A->bool) (v :A))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                    ((p :A->bool) (x :A)))) (x :A)))))))))))
        (((!) :(A->bool)->bool)
         (\(y :A).
          ((((==>) :bool->bool->bool)
            ((((IN) :A->(A->bool)->bool) (y :A))
             ((GSPEC :(A->bool)->A->bool)
              (\(v :A).
               (((?) :(A->bool)->bool)
                (\(x :A).
                 ((((SETSPEC :A->bool->A->bool) (v :A))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                    ((p :A->bool) (x :A)))) (x :A))))))))
           (((?!) :(A#B->bool)->bool)
            (\(x :A#B).
             ((((/\) :bool->bool->bool)
               ((((IN) :A#B->(A#B->bool)->bool) (x :A#B))
                ((GSPEC :(A#B->bool)->A#B->bool)
                 (\(v :A#B).
                  (((?) :(A->bool)->bool)
                   (\(x :A).
                    (((?) :(B->bool)->bool)
                     (\(y :B).
                      ((((SETSPEC :A#B->bool->A#B->bool) (v :A#B))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :A->(A->bool)->bool) (x :A))
                           (s :A->bool)))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :B->(B->bool)->bool) (y :B))
                            (t :B->bool)))
                          ((((/\) :bool->bool->bool)
                            ((((=) :B->B->bool) (y :B))
                             ((f :A->B) (x :A))))
                           ((p :A->bool) (x :A))))))
                       ((((,) :A->B->A#B) (x :A)) (y :B)))))))))))
              ((((=) :A->A->bool) ((f' :A#B->A) (x :A#B))) (y :A)))))))))))) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\(x:A,y:B). x")),5,4,3,9;
    (CARD:(A->bool)->num)
    {(x:A) | (x:A) IN (s:A->bool) /\ (p:A->bool) (x:A)} =
    (CARD:(A#B->bool)->num)
    {(x:A),(y:B) | (x:A) IN (s:A->bool) /\
                   (y:B) IN (t:B->bool) /\
                   (y:B) = (f:A->B) (x:A) /\
                   (p:A->bool) (x:A)} [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_IMAGE_INJ_EQ),5,4,3,10;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC SYM_CONV),5,4,3,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CARD_SUBCROSS_SWAP = Miz3_inline.prove
 (`CARD {y,x | y IN 1..m /\ x IN 1..n /\ P x y} =
   CARD {x,y | x IN 1..n /\ y IN 1..m /\ P x y}`,
  ("@binding:100/reciprocity.ml:79:4:CARD_SUBCROSS_SWAP:0", {miz|parameter n m be num;
parameter P be num->num->bool;
(CARD:(num#num->bool)->num)
{(y:num),(x:num) | (y:num) IN 1..(m:num) /\
                   (x:num) IN 1..(n:num) /\
                   (P:num->num->bool) (x:num) (y:num)} =
(CARD:(num#num->bool)->num)
{(x:num),(y:num) | (x:num) IN 1..(n:num) /\
                   (y:num) IN 1..(m:num) /\
                   (P:num->num->bool) (x:num) (y:num)} [1]
proof
  !(p1:num) (p2:num).
      (p1:num) IN 1..(m:num) /\
      (p2:num) IN 1..(n:num) /\
      (P:num->num->bool) (p2:num) (p1:num)
      ==> (?(p1':num) (p2':num).
               ((p1':num) IN 1..(n:num) /\
                (p2':num) IN 1..(m:num) /\
                (P:num->num->bool) (p1':num) (p2':num)) /\
               (p2':num) = (p1:num) /\
               (p1':num) = (p2:num)) [2] by MESON_TAC [];
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(p1 :num).
      (((!) :(num->bool)->bool)
       (\(p2 :num).
        ((((==>) :bool->bool->bool)
          ((((IN) :num#num->(num#num->bool)->bool)
            ((((,) :num->num->num#num) (p1 :num)) (p2 :num)))
           ((GSPEC :(num#num->bool)->num#num->bool)
            (\(v :num#num).
             (((?) :(num->bool)->bool)
              (\(x :num).
               (((?) :(num->bool)->bool)
                (\(y :num).
                 ((((SETSPEC :num#num->bool->num#num->bool)
                    (v :num#num))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (y :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (m :num))))
                     (((P :num->num->bool) (x :num)) (y :num)))))
                  ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
         ((((IN) :num#num->(num#num->bool)->bool)
           ((((,) :num->num->num#num) (p2 :num)) (p1 :num)))
          ((GSPEC :(num#num->bool)->num#num->bool)
           (\(v :num#num).
            (((?) :(num->bool)->bool)
             (\(y :num).
              (((?) :(num->bool)->bool)
               (\(x :num).
                ((((SETSPEC :num#num->bool->num#num->bool)
                   (v :num#num))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (y :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (m :num))))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num))))
                    (((P :num->num->bool) (x :num)) (y :num)))))
                 ((((,) :num->num->num#num) (y :num)) (x :num))))))))))))))))
   (((!) :(num->bool)->bool)
    (\(p1 :num).
     (((!) :(num->bool)->bool)
      (\(p2 :num).
       ((((==>) :bool->bool->bool)
         ((((IN) :num#num->(num#num->bool)->bool)
           ((((,) :num->num->num#num) (p1 :num)) (p2 :num)))
          ((GSPEC :(num#num->bool)->num#num->bool)
           (\(v :num#num).
            (((?) :(num->bool)->bool)
             (\(y :num).
              (((?) :(num->bool)->bool)
               (\(x :num).
                ((((SETSPEC :num#num->bool->num#num->bool)
                   (v :num#num))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (y :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (m :num))))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num))))
                    (((P :num->num->bool) (x :num)) (y :num)))))
                 ((((,) :num->num->num#num) (y :num)) (x :num)))))))))))
        ((((/\) :bool->bool->bool)
          (((?) :(num->bool)->bool)
           (\(p1' :num).
            (((?) :(num->bool)->bool)
             (\(p2' :num).
              ((((/\) :bool->bool->bool)
                ((((IN) :num#num->(num#num->bool)->bool)
                  ((((,) :num->num->num#num) (p1' :num)) (p2' :num)))
                 ((GSPEC :(num#num->bool)->num#num->bool)
                  (\(v :num#num).
                   (((?) :(num->bool)->bool)
                    (\(x :num).
                     (((?) :(num->bool)->bool)
                      (\(y :num).
                       ((((SETSPEC :num#num->bool->num#num->bool)
                          (v :num#num))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))) (n :num))))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (y :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (m :num))))
                           (((P :num->num->bool) (x :num)) (y :num)))))
                        ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
               ((((=) :num#num->num#num->bool)
                 ((((,) :num->num->num#num) (p2' :num)) (p1' :num)))
                ((((,) :num->num->num#num) (p1 :num)) (p2 :num)))))))))
         (((!) :(num->bool)->bool)
          (\(p1' :num).
           (((!) :(num->bool)->bool)
            (\(p2' :num).
             (((!) :(num->bool)->bool)
              (\(p1'' :num).
               (((!) :(num->bool)->bool)
                (\(p2'' :num).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num#num->(num#num->bool)->bool)
                         ((((,) :num->num->num#num) (p1' :num))
                          (p2' :num)))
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
                                    (n :num))))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (y :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (m :num))))
                                  (((P :num->num->bool) (x :num))
                                   (y :num)))))
                               ((((,) :num->num->num#num) (x :num))
                                (y :num)))))))))))
                      ((((=) :num#num->num#num->bool)
                        ((((,) :num->num->num#num) (p2' :num))
                         (p1' :num)))
                       ((((,) :num->num->num#num) (p1 :num)) (p2 :num)))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num#num->(num#num->bool)->bool)
                        ((((,) :num->num->num#num) (p1'' :num))
                         (p2'' :num)))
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
                                   (n :num))))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (y :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 (((P :num->num->bool) (x :num))
                                  (y :num)))))
                              ((((,) :num->num->num#num) (x :num))
                               (y :num)))))))))))
                     ((((=) :num#num->num#num->bool)
                       ((((,) :num->num->num#num) (p2'' :num))
                        (p1'' :num)))
                      ((((,) :num->num->num#num) (p1 :num)) (p2 :num))))))
                  ((((=) :num#num->num#num->bool)
                    ((((,) :num->num->num#num) (p1' :num)) (p2' :num)))
                   ((((,) :num->num->num#num) (p1'' :num)) (p2'' :num))))))))))))))))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [IN_ELIM_PAIR_THM; PAIR_EQ]),2;
  ((((/\) :bool->bool->bool)
    (((!) :(num#num->bool)->bool)
     (\(x :num#num).
      ((((==>) :bool->bool->bool)
        ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
         ((GSPEC :(num#num->bool)->num#num->bool)
          (\(v :num#num).
           (((?) :(num->bool)->bool)
            (\(x :num).
             (((?) :(num->bool)->bool)
              (\(y :num).
               ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num))))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (y :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (m :num))))
                   (((P :num->num->bool) (x :num)) (y :num)))))
                ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
       ((((IN) :num#num->(num#num->bool)->bool)
         (((GABS :((num#num->num#num)->bool)->num#num->num#num)
           (\(f :num#num->num#num).
            (((!) :(num->bool)->bool)
             (\(x :num).
              (((!) :(num->bool)->bool)
               (\(y :num).
                (((GEQ :num#num->num#num->bool)
                  ((f :num#num->num#num)
                   ((((,) :num->num->num#num) (x :num)) (y :num))))
                 ((((,) :num->num->num#num) (y :num)) (x :num)))))))))
          (x :num#num)))
        ((GSPEC :(num#num->bool)->num#num->bool)
         (\(v :num#num).
          (((?) :(num->bool)->bool)
           (\(y :num).
            (((?) :(num->bool)->bool)
             (\(x :num).
              ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (y :num))
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (m :num))))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num))))
                  (((P :num->num->bool) (x :num)) (y :num)))))
               ((((,) :num->num->num#num) (y :num)) (x :num))))))))))))))
   (((!) :(num#num->bool)->bool)
    (\(y :num#num).
     ((((==>) :bool->bool->bool)
       ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
        ((GSPEC :(num#num->bool)->num#num->bool)
         (\(v :num#num).
          (((?) :(num->bool)->bool)
           (\(y :num).
            (((?) :(num->bool)->bool)
             (\(x :num).
              ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (y :num))
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (m :num))))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num))))
                  (((P :num->num->bool) (x :num)) (y :num)))))
               ((((,) :num->num->num#num) (y :num)) (x :num)))))))))))
      (((?!) :(num#num->bool)->bool)
       (\(x :num#num).
        ((((/\) :bool->bool->bool)
          ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
           ((GSPEC :(num#num->bool)->num#num->bool)
            (\(v :num#num).
             (((?) :(num->bool)->bool)
              (\(x :num).
               (((?) :(num->bool)->bool)
                (\(y :num).
                 ((((SETSPEC :num#num->bool->num#num->bool)
                    (v :num#num))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (y :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (m :num))))
                     (((P :num->num->bool) (x :num)) (y :num)))))
                  ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
         ((((=) :num#num->num#num->bool)
           (((GABS :((num#num->num#num)->bool)->num#num->num#num)
             (\(f :num#num->num#num).
              (((!) :(num->bool)->bool)
               (\(x :num).
                (((!) :(num->bool)->bool)
                 (\(y :num).
                  (((GEQ :num#num->num#num->bool)
                    ((f :num#num->num#num)
                     ((((,) :num->num->num#num) (x :num)) (y :num))))
                   ((((,) :num->num->num#num) (y :num)) (x :num)))))))))
            (x :num#num))) (y :num#num))))))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXISTS_UNIQUE_THM; FORALL_PAIR_THM; EXISTS_PAIR_THM]),3;
  ((((/\) :bool->bool->bool)
    ((FINITE :(num#num->bool)->bool)
     ((GSPEC :(num#num->bool)->num#num->bool)
      (\(v :num#num).
       (((?) :(num->bool)->bool)
        (\(x :num).
         (((?) :(num->bool)->bool)
          (\(y :num).
           ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
             ((((/\) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (n :num))))
              ((((/\) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (y :num))
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (m :num))))
               (((P :num->num->bool) (x :num)) (y :num)))))
            ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(num#num->bool)->bool)
      (\(x :num#num).
       ((((==>) :bool->bool->bool)
         ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
          ((GSPEC :(num#num->bool)->num#num->bool)
           (\(v :num#num).
            (((?) :(num->bool)->bool)
             (\(x :num).
              (((?) :(num->bool)->bool)
               (\(y :num).
                ((((SETSPEC :num#num->bool->num#num->bool)
                   (v :num#num))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num))))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (y :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (m :num))))
                    (((P :num->num->bool) (x :num)) (y :num)))))
                 ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
        ((((IN) :num#num->(num#num->bool)->bool)
          (((GABS :((num#num->num#num)->bool)->num#num->num#num)
            (\(f :num#num->num#num).
             (((!) :(num->bool)->bool)
              (\(x :num).
               (((!) :(num->bool)->bool)
                (\(y :num).
                 (((GEQ :num#num->num#num->bool)
                   ((f :num#num->num#num)
                    ((((,) :num->num->num#num) (x :num)) (y :num))))
                  ((((,) :num->num->num#num) (y :num)) (x :num)))))))))
           (x :num#num)))
         ((GSPEC :(num#num->bool)->num#num->bool)
          (\(v :num#num).
           (((?) :(num->bool)->bool)
            (\(y :num).
             (((?) :(num->bool)->bool)
              (\(x :num).
               ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (y :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (m :num))))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num))))
                   (((P :num->num->bool) (x :num)) (y :num)))))
                ((((,) :num->num->num#num) (y :num)) (x :num))))))))))))))
    (((!) :(num#num->bool)->bool)
     (\(y :num#num).
      ((((==>) :bool->bool->bool)
        ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
         ((GSPEC :(num#num->bool)->num#num->bool)
          (\(v :num#num).
           (((?) :(num->bool)->bool)
            (\(y :num).
             (((?) :(num->bool)->bool)
              (\(x :num).
               ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (y :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (m :num))))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num))))
                   (((P :num->num->bool) (x :num)) (y :num)))))
                ((((,) :num->num->num#num) (y :num)) (x :num)))))))))))
       (((?!) :(num#num->bool)->bool)
        (\(x :num#num).
         ((((/\) :bool->bool->bool)
           ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
            ((GSPEC :(num#num->bool)->num#num->bool)
             (\(v :num#num).
              (((?) :(num->bool)->bool)
               (\(x :num).
                (((?) :(num->bool)->bool)
                 (\(y :num).
                  ((((SETSPEC :num#num->bool->num#num->bool)
                     (v :num#num))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (n :num))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (m :num))))
                      (((P :num->num->bool) (x :num)) (y :num)))))
                   ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
          ((((=) :num#num->num#num->bool)
            (((GABS :((num#num->num#num)->bool)->num#num->num#num)
              (\(f :num#num->num#num).
               (((!) :(num->bool)->bool)
                (\(x :num).
                 (((!) :(num->bool)->bool)
                  (\(y :num).
                   (((GEQ :num#num->num#num->bool)
                     ((f :num#num->num#num)
                      ((((,) :num->num->num#num) (x :num)) (y :num))))
                    ((((,) :num->num->num#num) (y :num)) (x :num)))))))))
             (x :num#num))) (y :num#num)))))))))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_SIMP_TAC [FINITE_SUBCROSS; FINITE_NUMSEG]),4;
  (((?) :((num#num->num#num)->bool)->bool)
   (\(f :num#num->num#num).
    ((((/\) :bool->bool->bool)
      ((FINITE :(num#num->bool)->bool)
       ((GSPEC :(num#num->bool)->num#num->bool)
        (\(v :num#num).
         (((?) :(num->bool)->bool)
          (\(x :num).
           (((?) :(num->bool)->bool)
            (\(y :num).
             ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (n :num))))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (y :num))
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (m :num))))
                 (((P :num->num->bool) (x :num)) (y :num)))))
              ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(num#num->bool)->bool)
        (\(x :num#num).
         ((((==>) :bool->bool->bool)
           ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
            ((GSPEC :(num#num->bool)->num#num->bool)
             (\(v :num#num).
              (((?) :(num->bool)->bool)
               (\(x :num).
                (((?) :(num->bool)->bool)
                 (\(y :num).
                  ((((SETSPEC :num#num->bool->num#num->bool)
                     (v :num#num))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (n :num))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (m :num))))
                      (((P :num->num->bool) (x :num)) (y :num)))))
                   ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
          ((((IN) :num#num->(num#num->bool)->bool)
            ((f :num#num->num#num) (x :num#num)))
           ((GSPEC :(num#num->bool)->num#num->bool)
            (\(v :num#num).
             (((?) :(num->bool)->bool)
              (\(y :num).
               (((?) :(num->bool)->bool)
                (\(x :num).
                 ((((SETSPEC :num#num->bool->num#num->bool)
                    (v :num#num))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (y :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (m :num))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (n :num))))
                     (((P :num->num->bool) (x :num)) (y :num)))))
                  ((((,) :num->num->num#num) (y :num)) (x :num))))))))))))))
      (((!) :(num#num->bool)->bool)
       (\(y :num#num).
        ((((==>) :bool->bool->bool)
          ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
           ((GSPEC :(num#num->bool)->num#num->bool)
            (\(v :num#num).
             (((?) :(num->bool)->bool)
              (\(y :num).
               (((?) :(num->bool)->bool)
                (\(x :num).
                 ((((SETSPEC :num#num->bool->num#num->bool)
                    (v :num#num))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (y :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (m :num))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (n :num))))
                     (((P :num->num->bool) (x :num)) (y :num)))))
                  ((((,) :num->num->num#num) (y :num)) (x :num)))))))))))
         (((?!) :(num#num->bool)->bool)
          (\(x :num#num).
           ((((/\) :bool->bool->bool)
             ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
              ((GSPEC :(num#num->bool)->num#num->bool)
               (\(v :num#num).
                (((?) :(num->bool)->bool)
                 (\(x :num).
                  (((?) :(num->bool)->bool)
                   (\(y :num).
                    ((((SETSPEC :num#num->bool->num#num->bool)
                       (v :num#num))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (n :num))))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (y :num))
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num))))
                        (((P :num->num->bool) (x :num)) (y :num)))))
                     ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
            ((((=) :num#num->num#num->bool)
              ((f :num#num->num#num) (x :num#num))) (y :num#num)))))))))))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\(x:num,y:num). (y,x)")),5;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC CARD_IMAGE_INJ_EQ),6;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* What it means to be a quadratic residue. I keep in the "mod p" as what    *)
(* I think is a more intuitive notation.                                     *)
(*                                                                           *)
(* We might explicitly assume that the two numbers are coprime, ruling out   *)
(* the degenerate case of 0 as a quadratic residue. But this seems simpler.  *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("is_quadratic_residue",(12,"right"));;

let is_quadratic_residue = new_definition
 `y is_quadratic_residue rel <=> ?x. (x EXP 2 == y) (rel)`;;

(* ------------------------------------------------------------------------- *)
(* Alternative formulation for special cases.                                *)
(* ------------------------------------------------------------------------- *)

let IS_QUADRATIC_RESIDUE = Miz3_inline.prove
 (`!a p. ~(p = 0) /\ ~(p divides a)
         ==> (a is_quadratic_residue (mod p) <=>
                 ?x. 0 < x /\ x < p /\ (x EXP 2 == a) (mod p))`,
  ("@binding:100/reciprocity.ml:105:4:IS_QUADRATIC_RESIDUE:0", {miz|!(a:num) (p:num).
    ~((p:num) = 0) /\ ~(num_divides:num->num->bool) (p:num) (a:num)
    ==> ((a:num) is_quadratic_residue
         (num_mod:num->num->num->bool) (p:num)) =
        (?(x:num).
             0 < (x:num) /\
             (x:num) < (p:num) /\
             ((x:num) EXP 2 == (a:num))
             ((num_mod:num->num->num->bool) (p:num))) [1]
proof
  let a p be num;
  ~((p:num) = 0) /\ ~(num_divides:num->num->bool) (p:num) (a:num)
  ==> (?(x:num).
           ((x:num) * (x:num) == (a:num))
           ((num_mod:num->num->num->bool) (p:num))) =
      (?(x:num).
           0 < (x:num) /\
           (x:num) < (p:num) /\
           ((x:num) * (x:num) == (a:num))
           ((num_mod:num->num->num->bool) (p:num))) [2]
  proof
    assume ~((p:num) = 0) /\
           ~(num_divides:num->num->bool) (p:num) (a:num) [3];
    !(x:num).
        ((x:num) * (x:num) == (a:num))
        ((num_mod:num->num->num->bool) (p:num))
        ==> (?(x:num).
                 0 < (x:num) /\
                 (x:num) < (p:num) /\
                 ((x:num) * (x:num) == (a:num))
                 ((num_mod:num->num->num->bool) (p:num))) [4]
    proof
      let x be num;
      assume ((x:num) * (x:num) == (a:num))
             ((num_mod:num->num->num->bool) (p:num)) [5];
      0 < (x:num) MOD (p:num) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LT_NZ; GSYM DIVIDES_MOD; CONG_DIVIDES; DIVIDES_LMUL]),3,5;
      ((x:num) * (x:num) == (a:num))
      ((num_mod:num->num->num->bool) (p:num))
      ==> ((x:num) MOD (p:num) * (x:num) MOD (p:num) == (a:num))
          ((num_mod:num->num->num->bool) (p:num)) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [CONG; MOD_MULT_MOD2]),3;
      ((x:num) MOD (p:num) * (x:num) MOD (p:num) == (a:num))
      ((num_mod:num->num->num->bool) (p:num)) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "(x * x == a) (mod p)")),3,5,7;
      0 < (x:num) MOD (p:num) /\
      ((x:num) MOD (p:num) * (x:num) MOD (p:num) == (a:num))
      ((num_mod:num->num->num->bool) (p:num)) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),3,5,6,8;
      0 < (x:num) MOD (p:num) /\
      (x:num) MOD (p:num) < (p:num) /\
      ((x:num) MOD (p:num) * (x:num) MOD (p:num) == (a:num))
      ((num_mod:num->num->num->bool) (p:num)) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [DIVISION]),3,5,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "x MOD p")),3,5,10;
    (?(x:num).
         ((x:num) * (x:num) == (a:num))
         ((num_mod:num->num->num->bool) (p:num)))
    ==> (?(x:num).
             0 < (x:num) /\
             (x:num) < (p:num) /\
             ((x:num) * (x:num) == (a:num))
             ((num_mod:num->num->num->bool) (p:num))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "x:num"))),3,4;
    (?(x:num).
         0 < (x:num) /\
         (x:num) < (p:num) /\
         ((x:num) * (x:num) == (a:num))
         ((num_mod:num->num->num->bool) (p:num)))
    ==> (?(x:num).
             ((x:num) * (x:num) == (a:num))
             ((num_mod:num->num->num->bool) (p:num))) [12]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),3;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),3,11,12;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [is_quadratic_residue; EXP_2]),2;
|miz}));;

let IS_QUADRATIC_RESIDUE_COMMON = Miz3_inline.prove
 (`!a p. prime p /\ coprime(a,p)
         ==> (a is_quadratic_residue (mod p) <=>
                 ?x. 0 < x /\ x < p /\ (x EXP 2 == a) (mod p))`,
  ("@binding:100/reciprocity.ml:117:4:IS_QUADRATIC_RESIDUE_COMMON:0", {miz|!(a:num) (p:num).
    (prime:num->bool) (p:num) /\
    (num_coprime:num#num->bool) ((a:num),(p:num))
    ==> ((a:num) is_quadratic_residue
         (num_mod:num->num->num->bool) (p:num)) =
        (?(x:num).
             0 < (x:num) /\
             (x:num) < (p:num) /\
             ((x:num) EXP 2 == (a:num))
             ((num_mod:num->num->num->bool) (p:num))) [1]
proof
  !(a:num) (p:num).
      (num_coprime:num#num->bool) ((a:num),(p:num))
      ==> (prime:num->bool) (p:num)
      ==> ((a:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (p:num)) =
          (?(x:num).
               0 < (x:num) /\
               (x:num) < (p:num) /\
               ((x:num) EXP 2 == (a:num))
               ((num_mod:num->num->num->bool) (p:num))) [2]
  proof
    let a p be num;
    assume (num_coprime:num#num->bool) ((a:num),(p:num)) [3];
    assume (prime:num->bool) (p:num) [4];
    ~((p:num) = 0) /\ ~(num_divides:num->num->bool) (p:num) (a:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [COPRIME_PRIME; DIVIDES_REFL; PRIME_0]),4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC IS_QUADRATIC_RESIDUE),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some lemmas about dual pairs; these would be more natural over Z.         *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_RESIDUE_PAIR_ADD = Miz3_inline.prove
 (`!p x y. prime p
           ==> (((x + y) EXP 2 == x EXP 2) (mod p) <=>
                 p divides y \/ p divides (2 * x + y))`,
  ("@binding:100/reciprocity.ml:128:4:QUADRATIC_RESIDUE_PAIR_ADD:0", {miz|!(p:num) (x:num) (y:num).
    (prime:num->bool) (p:num)
    ==> (((x:num) + (y:num)) EXP 2 == (x:num) EXP 2)
        ((num_mod:num->num->num->bool) (p:num)) =
        ((num_divides:num->num->bool) (p:num) (y:num) \/
         (num_divides:num->num->bool) (p:num) (2 * (x:num) + (y:num))) [1]
proof
  !(p:num) (x:num) (y:num).
      (prime:num->bool) (p:num)
      ==> ((y:num) * ((y:num) + 2 * (x:num)) + (x:num) EXP 2 ==
           (x:num) EXP 2)
          ((num_mod:num->num->num->bool) (p:num)) =
          ((num_divides:num->num->bool) (p:num) (y:num) \/
           (num_divides:num->num->bool) (p:num) (2 * (x:num) + (y:num))) [2]
    by SIMP_TAC [CONG_ADD_RCANCEL_EQ_0; CONG_0; PRIME_DIVPROD_EQ; ADD_SYM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [NUM_RING (parse_term "(x + y) EXP 2 = y * (y + 2 * x) + x EXP 2")]),2;
|miz}));;

let QUADRATIC_RESIDUE_PAIR = Miz3_inline.prove
 (`!p x y. prime p
           ==> ((x EXP 2 == y EXP 2) (mod p) <=>
                 p divides (x + y) \/ p divides (dist(x,y)))`,
  ("@binding:100/reciprocity.ml:135:4:QUADRATIC_RESIDUE_PAIR:0", {miz|!(p:num) (x:num) (y:num).
    (prime:num->bool) (p:num)
    ==> ((x:num) EXP 2 == (y:num) EXP 2)
        ((num_mod:num->num->num->bool) (p:num)) =
        ((num_divides:num->num->bool) (p:num) ((x:num) + (y:num)) \/
         (num_divides:num->num->bool) (p:num)
         ((dist:num#num->num) ((x:num),(y:num)))) [1]
proof
  let p be num;
  !(x:num) (y:num).
      ((prime:num->bool) (p:num)
       ==> ((x:num) EXP 2 == (y:num) EXP 2)
           ((num_mod:num->num->num->bool) (p:num)) =
           ((num_divides:num->num->bool) (p:num) ((x:num) + (y:num)) \/
            (num_divides:num->num->bool) (p:num)
            ((dist:num#num->num) ((x:num),(y:num))))) =
      ((prime:num->bool) (p:num)
       ==> ((y:num) EXP 2 == (x:num) EXP 2)
           ((num_mod:num->num->num->bool) (p:num)) =
           ((num_divides:num->num->bool) (p:num) ((y:num) + (x:num)) \/
            (num_divides:num->num->bool) (p:num)
            ((dist:num#num->num) ((y:num),(x:num))))) [2]
    by MESON_TAC [DIST_SYM; CONG_SYM; ADD_SYM];
  !(d:num) (x:num) (y:num).
      (prime:num->bool) (p:num)
      ==> (y:num) = (x:num) + (d:num)
      ==> ((x:num) EXP 2 == (y:num) EXP 2)
          ((num_mod:num->num->num->bool) (p:num)) =
          ((num_divides:num->num->bool) (p:num) ((x:num) + (y:num)) \/
           (num_divides:num->num->bool) (p:num)
           ((dist:num#num->num) ((x:num),(y:num)))) [3]
  proof
    let d x y be num;
    assume (prime:num->bool) (p:num) [4];
    assume (y:num) = (x:num) + (d:num) [5];
    ((num_divides:num->num->bool) (p:num) (d:num) \/
     (num_divides:num->num->bool) (p:num) (2 * (x:num) + (d:num))) =
    ((num_divides:num->num->bool) (p:num) ((x:num) + (x:num) + (d:num)) \/
     (num_divides:num->num->bool) (p:num)
     ((dist:num#num->num) ((x:num),(x:num) + (d:num)))) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC
  [DIST_RADD_0; ARITH_RULE (parse_term "x + x + d = 2 * x + d"); DISJ_ACI]),5,4;
    (((x:num) + (d:num)) EXP 2 == (x:num) EXP 2)
    ((num_mod:num->num->num->bool) (p:num)) =
    ((num_divides:num->num->bool) (p:num) ((x:num) + (x:num) + (d:num)) \/
     (num_divides:num->num->bool) (p:num)
     ((dist:num#num->num) ((x:num),(x:num) + (d:num)))) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [QUADRATIC_RESIDUE_PAIR_ADD]),5,4,6;
    ((x:num) EXP 2 == ((x:num) + (d:num)) EXP 2)
    ((num_mod:num->num->num->bool) (p:num)) =
    ((num_divides:num->num->bool) (p:num) ((x:num) + (x:num) + (d:num)) \/
     (num_divides:num->num->bool) (p:num)
     ((dist:num#num->num) ((x:num),(x:num) + (d:num)))) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [CONG_SYM]),5,4,7;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,4,8;
  !(x:num) (y:num).
      (?(d:num). (y:num) = (x:num) + (d:num))
      ==> (prime:num->bool) (p:num)
      ==> ((x:num) EXP 2 == (y:num) EXP 2)
          ((num_mod:num->num->num->bool) (p:num)) =
          ((num_divides:num->num->bool) (p:num) ((x:num) + (y:num)) \/
           (num_divides:num->num->bool) (p:num)
           ((dist:num#num->num) ((x:num),(y:num)))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
  !(x:num) (y:num).
      (x:num) <= (y:num)
      ==> (prime:num->bool) (p:num)
      ==> ((x:num) EXP 2 == (y:num) EXP 2)
          ((num_mod:num->num->num->bool) (p:num)) =
          ((num_divides:num->num->bool) (p:num) ((x:num) + (y:num)) \/
           (num_divides:num->num->bool) (p:num)
           ((dist:num#num->num) ((x:num),(y:num)))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_EXISTS]),9;
  (!(x:num) (y:num).
       ((prime:num->bool) (p:num)
        ==> ((x:num) EXP 2 == (y:num) EXP 2)
            ((num_mod:num->num->num->bool) (p:num)) =
            ((num_divides:num->num->bool) (p:num) ((x:num) + (y:num)) \/
             (num_divides:num->num->bool) (p:num)
             ((dist:num#num->num) ((x:num),(y:num))))) =
       ((prime:num->bool) (p:num)
        ==> ((y:num) EXP 2 == (x:num) EXP 2)
            ((num_mod:num->num->num->bool) (p:num)) =
            ((num_divides:num->num->bool) (p:num) ((y:num) + (x:num)) \/
             (num_divides:num->num->bool) (p:num)
             ((dist:num#num->num) ((y:num),(x:num)))))) /\
  (!(x:num) (y:num).
       (x:num) <= (y:num)
       ==> (prime:num->bool) (p:num)
       ==> ((x:num) EXP 2 == (y:num) EXP 2)
           ((num_mod:num->num->num->bool) (p:num)) =
           ((num_divides:num->num->bool) (p:num) ((x:num) + (y:num)) \/
            (num_divides:num->num->bool) (p:num)
            ((dist:num#num->num) ((x:num),(y:num))))) [11]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,10;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC WLOG_LE),11;
|miz}));;

let IS_QUADRATIC_RESIDUE_PAIR = Miz3_inline.prove
 (`!a p. prime p /\ coprime(a,p)
         ==> (a is_quadratic_residue (mod p) <=>
                 ?x y. 0 < x /\ x < p /\ 0 < y /\ y < p /\ x + y = p /\
                       (x EXP 2 == a) (mod p) /\ (y EXP 2 == a) (mod p) /\
                       !z. 0 < z /\ z < p /\ (z EXP 2 == a) (mod p)
                           ==> z = x \/ z = y)`,
  ("@binding:100/reciprocity.ml:145:4:IS_QUADRATIC_RESIDUE_PAIR:0", {miz|!(a:num) (p:num).
    (prime:num->bool) (p:num) /\
    (num_coprime:num#num->bool) ((a:num),(p:num))
    ==> ((a:num) is_quadratic_residue
         (num_mod:num->num->num->bool) (p:num)) =
        (?(x:num) (y:num).
             0 < (x:num) /\
             (x:num) < (p:num) /\
             0 < (y:num) /\
             (y:num) < (p:num) /\
             (x:num) + (y:num) = (p:num) /\
             ((x:num) EXP 2 == (a:num))
             ((num_mod:num->num->num->bool) (p:num)) /\
             ((y:num) EXP 2 == (a:num))
             ((num_mod:num->num->num->bool) (p:num)) /\
             (!(z:num).
                  0 < (z:num) /\
                  (z:num) < (p:num) /\
                  ((z:num) EXP 2 == (a:num))
                  ((num_mod:num->num->num->bool) (p:num))
                  ==> (z:num) = (x:num) \/ (z:num) = (y:num))) [1]
proof
  !(a:num) (p:num).
      (num_coprime:num#num->bool) ((a:num),(p:num))
      ==> (prime:num->bool) (p:num)
      ==> (?(x:num).
               0 < (x:num) /\
               (x:num) < (p:num) /\
               ((x:num) EXP 2 == (a:num))
               ((num_mod:num->num->num->bool) (p:num))) =
          (?(x:num) (y:num).
               0 < (x:num) /\
               (x:num) < (p:num) /\
               0 < (y:num) /\
               (y:num) < (p:num) /\
               (x:num) + (y:num) = (p:num) /\
               ((x:num) EXP 2 == (a:num))
               ((num_mod:num->num->num->bool) (p:num)) /\
               ((y:num) EXP 2 == (a:num))
               ((num_mod:num->num->num->bool) (p:num)) /\
               (!(z:num).
                    0 < (z:num) /\
                    (z:num) < (p:num) /\
                    ((z:num) EXP 2 == (a:num))
                    ((num_mod:num->num->num->bool) (p:num))
                    ==> (z:num) = (x:num) \/ (z:num) = (y:num))) [2]
  proof
    let a p be num;
    assume (num_coprime:num#num->bool) ((a:num),(p:num)) [3];
    assume (prime:num->bool) (p:num) [4];
    !(x:num).
        ((x:num) EXP 2 == (a:num))
        ((num_mod:num->num->num->bool) (p:num))
        ==> (x:num) < (p:num)
        ==> 0 < (x:num)
        ==> (?(x:num) (y:num).
                 0 < (x:num) /\
                 (x:num) < (p:num) /\
                 0 < (y:num) /\
                 (y:num) < (p:num) /\
                 (x:num) + (y:num) = (p:num) /\
                 ((x:num) EXP 2 == (a:num))
                 ((num_mod:num->num->num->bool) (p:num)) /\
                 ((y:num) EXP 2 == (a:num))
                 ((num_mod:num->num->num->bool) (p:num)) /\
                 (!(z:num).
                      0 < (z:num) /\
                      (z:num) < (p:num) /\
                      ((z:num) EXP 2 == (a:num))
                      ((num_mod:num->num->num->bool) (p:num))
                      ==> (z:num) = (x:num) \/ (z:num) = (y:num))) [5]
    proof
      let x be num;
      assume ((x:num) EXP 2 == (a:num))
             ((num_mod:num->num->num->bool) (p:num)) [6];
      assume (x:num) < (p:num) [7];
      assume 0 < (x:num) [8];
      ((x:num) EXP 2 == ((p:num) - (x:num)) EXP 2)
      ((num_mod:num->num->num->bool) (p:num))
      ==> (((p:num) - (x:num)) EXP 2 == (a:num))
          ((num_mod:num->num->num->bool) (p:num)) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [CONG_TRANS; CONG_SYM]),3,8,7,6;
      ((x:num) EXP 2 == ((p:num) - (x:num)) EXP 2)
      ((num_mod:num->num->num->bool) (p:num)) =
      ((num_divides:num->num->bool) (p:num)
       ((x:num) + (p:num) - (x:num)) \/
       (num_divides:num->num->bool) (p:num)
       ((dist:num#num->num) ((x:num),(p:num) - (x:num))))
      ==> (((p:num) - (x:num)) EXP 2 == (a:num))
          ((num_mod:num->num->num->bool) (p:num)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "x < p ==> x + (p - x) = p"); DIVIDES_REFL]),3,8,7,6,9;
      (!(x:num) (y:num).
           ((x:num) EXP 2 == (y:num) EXP 2)
           ((num_mod:num->num->num->bool) (p:num)) =
           ((num_divides:num->num->bool) (p:num) ((x:num) + (y:num)) \/
            (num_divides:num->num->bool) (p:num)
            ((dist:num#num->num) ((x:num),(y:num)))))
      ==> (((p:num) - (x:num)) EXP 2 == (a:num))
          ((num_mod:num->num->num->bool) (p:num)) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "x:num"; parse_term "p - x:num"]))),3,8,7,6,10;
      (((p:num) - (x:num)) EXP 2 == (a:num))
      ((num_mod:num->num->num->bool) (p:num)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP QUADRATIC_RESIDUE_PAIR))),4,3,8,7,6,11;
      !(z:num).
          ((z:num) EXP 2 == (a:num))
          ((num_mod:num->num->num->bool) (p:num))
          ==> (z:num) < (p:num)
          ==> 0 < (z:num)
          ==> (z:num) = (x:num) \/ (z:num) = (p:num) - (x:num) [13]
      proof
        let z be num;
        assume ((z:num) EXP 2 == (a:num))
               ((num_mod:num->num->num->bool) (p:num)) [14];
        assume (z:num) < (p:num) [15];
        assume 0 < (z:num) [16];
        ((x:num) EXP 2 == (z:num) EXP 2)
        ((num_mod:num->num->num->bool) (p:num)) [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CONG_TRANS; CONG_SYM]),3,8,7,6,16,15,14;
        (x:num) = 0 /\ (z:num) = 0 \/
        (x:num) + (z:num) = (p:num) \/
        2 * (p:num) <= (x:num) + (z:num)
        ==> (z:num) = (x:num) \/ (z:num) = (p:num) - (x:num) [18]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,8,7,6,16,15,14;
        (x:num) + (z:num) = 0 \/
        (x:num) + (z:num) = (p:num) \/
        2 * (p:num) <= (x:num) + (z:num)
        ==> (z:num) = (x:num) \/ (z:num) = (p:num) - (x:num) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_EQ_0; DIST_EQ_0]),3,8,7,6,16,15,14,18;
        (x:num) = (z:num) \/
        (x:num) - (z:num) + (z:num) - (x:num) = (p:num) \/
        2 * (p:num) <= (x:num) - (z:num) + (z:num) - (x:num)
        ==> (z:num) = (x:num) \/ (z:num) = (p:num) - (x:num) [20]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,8,7,6,16,15,14;
        (x:num) = (z:num) \/
        (dist:num#num->num) ((x:num),(z:num)) = (p:num) \/
        2 * (p:num) <= (dist:num#num->num) ((x:num),(z:num))
        ==> (z:num) = (x:num) \/ (z:num) = (p:num) - (x:num) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [dist]),3,8,7,6,16,15,14,20;
        (dist:num#num->num) ((x:num),(z:num)) = 0 \/
        (dist:num#num->num) ((x:num),(z:num)) = (p:num) \/
        2 * (p:num) <= (dist:num#num->num) ((x:num),(z:num))
        ==> (z:num) = (x:num) \/ (z:num) = (p:num) - (x:num) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_EQ_0; DIST_EQ_0]),3,8,7,6,16,15,14,21;
        (num_divides:num->num->bool) (p:num) ((x:num) + (z:num)) \/
        (num_divides:num->num->bool) (p:num)
        ((dist:num#num->num) ((x:num),(z:num)))
        ==> (z:num) = (x:num) \/ (z:num) = (p:num) - (x:num) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN ((o) MP_TAC (MATCH_MP DIVIDES_CASES)))),3,8,7,6,16,15,14,19,22;
        ((x:num) EXP 2 == (z:num) EXP 2)
        ((num_mod:num->num->num->bool) (p:num)) =
        ((num_divides:num->num->bool) (p:num) ((x:num) + (z:num)) \/
         (num_divides:num->num->bool) (p:num)
         ((dist:num#num->num) ((x:num),(z:num))))
        ==> (z:num) = (x:num) \/ (z:num) = (p:num) - (x:num) [24] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(x EXP 2 == z EXP 2) (mod p)")
  (fun th -> SIMP_TAC [th])),3,8,7,6,16,15,14,17,23;
        (!(x:num) (y:num).
             ((x:num) EXP 2 == (y:num) EXP 2)
             ((num_mod:num->num->num->bool) (p:num)) =
             ((num_divides:num->num->bool) (p:num) ((x:num) + (y:num)) \/
              (num_divides:num->num->bool) (p:num)
              ((dist:num#num->num) ((x:num),(y:num)))))
        ==> (z:num) = (x:num) \/ (z:num) = (p:num) - (x:num) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "x:num"; parse_term "z:num"]))),3,8,7,6,16,15,14,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP QUADRATIC_RESIDUE_PAIR))),4,3,8,7,6,16,15,14,25;
      (((p:num) - (x:num)) EXP 2 == (a:num))
      ((num_mod:num->num->num->bool) (p:num)) /\
      (!(z:num).
           0 < (z:num) /\
           (z:num) < (p:num) /\
           ((z:num) EXP 2 == (a:num))
           ((num_mod:num->num->num->bool) (p:num))
           ==> (z:num) = (x:num) \/ (z:num) = (p:num) - (x:num)) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),4,3,8,7,6,12,13;
      0 < (x:num) /\
      (x:num) < (p:num) /\
      0 < (p:num) - (x:num) /\
      (p:num) - (x:num) < (p:num) /\
      (x:num) + (p:num) - (x:num) = (p:num) /\
      ((x:num) EXP 2 == (a:num))
      ((num_mod:num->num->num->bool) (p:num)) /\
      (((p:num) - (x:num)) EXP 2 == (a:num))
      ((num_mod:num->num->num->bool) (p:num)) /\
      (!(z:num).
           0 < (z:num) /\
           (z:num) < (p:num) /\
           ((z:num) EXP 2 == (a:num))
           ((num_mod:num->num->num->bool) (p:num))
           ==> (z:num) = (x:num) \/ (z:num) = (p:num) - (x:num)) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE
     (parse_term
        "0 < x /\\ x < p ==> 0 < p - x /\\ p - x < p /\\ x + (p - x) = p")]),4,3,8,7,6,26;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "x:num"; parse_term "p - x:num"]),4,3,8,7,6,27;
    (?(x:num).
         0 < (x:num) /\
         (x:num) < (p:num) /\
         ((x:num) EXP 2 == (a:num))
         ((num_mod:num->num->num->bool) (p:num)))
    ==> (?(x:num) (y:num).
             0 < (x:num) /\
             (x:num) < (p:num) /\
             0 < (y:num) /\
             (y:num) < (p:num) /\
             (x:num) + (y:num) = (p:num) /\
             ((x:num) EXP 2 == (a:num))
             ((num_mod:num->num->num->bool) (p:num)) /\
             ((y:num) EXP 2 == (a:num))
             ((num_mod:num->num->num->bool) (p:num)) /\
             (!(z:num).
                  0 < (z:num) /\
                  (z:num) < (p:num) /\
                  ((z:num) EXP 2 == (a:num))
                  ((num_mod:num->num->num->bool) (p:num))
                  ==> (z:num) = (x:num) \/ (z:num) = (y:num))) [28]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:num") STRIP_ASSUME_TAC)),4,3,5;
    (?(x:num) (y:num).
         0 < (x:num) /\
         (x:num) < (p:num) /\
         0 < (y:num) /\
         (y:num) < (p:num) /\
         (x:num) + (y:num) = (p:num) /\
         ((x:num) EXP 2 == (a:num))
         ((num_mod:num->num->num->bool) (p:num)) /\
         ((y:num) EXP 2 == (a:num))
         ((num_mod:num->num->num->bool) (p:num)) /\
         (!(z:num).
              0 < (z:num) /\
              (z:num) < (p:num) /\
              ((z:num) EXP 2 == (a:num))
              ((num_mod:num->num->num->bool) (p:num))
              ==> (z:num) = (x:num) \/ (z:num) = (y:num)))
    ==> (?(x:num).
             0 < (x:num) /\
             (x:num) < (p:num) /\
             ((x:num) EXP 2 == (a:num))
             ((num_mod:num->num->num->bool) (p:num))) [29]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),4,3,28,29;
  !(a:num) (p:num).
      (prime:num->bool) (p:num) /\
      (num_coprime:num#num->bool) ((a:num),(p:num))
      ==> (?(x:num).
               0 < (x:num) /\
               (x:num) < (p:num) /\
               ((x:num) EXP 2 == (a:num))
               ((num_mod:num->num->num->bool) (p:num))) =
          (?(x:num) (y:num).
               0 < (x:num) /\
               (x:num) < (p:num) /\
               0 < (y:num) /\
               (y:num) < (p:num) /\
               (x:num) + (y:num) = (p:num) /\
               ((x:num) EXP 2 == (a:num))
               ((num_mod:num->num->num->bool) (p:num)) /\
               ((y:num) EXP 2 == (a:num))
               ((num_mod:num->num->num->bool) (p:num)) /\
               (!(z:num).
                    0 < (z:num) /\
                    (z:num) < (p:num) /\
                    ((z:num) EXP 2 == (a:num))
                    ((num_mod:num->num->num->bool) (p:num))
                    ==> (z:num) = (x:num) \/ (z:num) = (y:num))) [30]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [IS_QUADRATIC_RESIDUE_COMMON]),30;
|miz}));;

let QUADRATIC_RESIDUE_PAIR_PRODUCT = Miz3_inline.prove
 (`!p x. 0 < x /\ x < p /\ (x EXP 2 == a) (mod p)
         ==> (x * (p - x) == (p - 1) * a) (mod p)`,
  ("@binding:100/reciprocity.ml:170:4:QUADRATIC_RESIDUE_PAIR_PRODUCT:0", {miz|parameter a be num;
!(p:num) (x:num).
    0 < (x:num) /\
    (x:num) < (p:num) /\
    ((x:num) EXP 2 == (a:num)) ((num_mod:num->num->num->bool) (p:num))
    ==> ((x:num) * ((p:num) - (x:num)) == ((p:num) - 1) * (a:num))
        ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  !(x:num) (p:num).
      ((x:num) EXP 2 == (a:num))
      ((num_mod:num->num->num->bool) (p:num))
      ==> (x:num) < (p:num)
      ==> 0 < (x:num)
      ==> ((x:num) * ((p:num) - (x:num)) == ((p:num) - 1) * (a:num))
          ((num_mod:num->num->num->bool) (p:num)) [2]
  proof
    let x p be num;
    assume ((x:num) EXP 2 == (a:num))
           ((num_mod:num->num->num->bool) (p:num)) [3];
    assume (x:num) < (p:num) [4];
    assume 0 < (x:num) [5];
    1 <= (p:num)
    ==> ((x:num) * ((p:num) - (x:num)) == ((p:num) - 1) * (a:num))
        ((num_mod:num->num->num->bool) (p:num)) [6]
    proof
      assume 1 <= (p:num) [7];
      ?(q1:num) (q2:num).
          (x:num) * (p:num) + (p:num) * (q1:num) =
          (a:num) * (p:num) + (p:num) * (q2:num) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ADD_SYM; MULT_SYM]),5,4,3,7;
      ((x:num) * (p:num) == (a:num) * (p:num))
      ((num_mod:num->num->num->bool) (p:num)) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [cong; nat_mod]),5,4,3,7,8;
      ((x:num) * ((p:num) - (x:num)) + (x:num) EXP 2 ==
       (a:num) * ((p:num) - 1) + (a:num) * 1)
      ((num_mod:num->num->num->bool) (p:num)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [LEFT_SUB_DISTRIB; EXP_2; SUB_ADD; LE_MULT_LCANCEL; LT_IMP_LE]),5,4,3,7,9;
      ((x:num) * ((p:num) - (x:num)) + (x:num) EXP 2 ==
       (a:num) * ((p:num) - 1) + (a:num))
      ((num_mod:num->num->num->bool) (p:num))
      ==> ((x:num) * ((p:num) - (x:num)) == ((p:num) - 1) * (a:num))
          ((num_mod:num->num->num->bool) (p:num)) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC
  [CONG_ADD; CONG_TRANS; CONG_SYM; CONG_REFL; MULT_SYM; CONG_ADD_RCANCEL]),5,4,3,7;
      ((x:num) * ((p:num) - (x:num)) + (x:num) EXP 2 ==
       (a:num) * ((p:num) - 1) + (a:num) * 1)
      ((num_mod:num->num->num->bool) (p:num))
      ==> ((x:num) * ((p:num) - (x:num)) == ((p:num) - 1) * (a:num))
          ((num_mod:num->num->num->bool) (p:num)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES]),5,4,3,7,11;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(x * (p - x) + x EXP 2 == a * (p - 1) + a * 1) (mod p)")
  MP_TAC),5,4,3,7,10,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) ASSUME_TAC (MP (ARITH_RULE (parse_term "x < p ==> 1 <= p"))))),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Define the Legendre symbol.                                               *)
(* ------------------------------------------------------------------------- *)

let legendre = new_definition
 `(legendre:num#num->int)(a,p) =
        if ~(coprime(a,p)) then &0
        else if a is_quadratic_residue (mod p) then &1
        else --(&1)`;;

(* ------------------------------------------------------------------------- *)
(* Definition of iterated product.                                           *)
(* ------------------------------------------------------------------------- *)

let nproduct = new_definition `nproduct = iterate ( * )`;;

let CONG_NPRODUCT = Miz3_inline.prove
 (`!f g s. FINITE s /\ (!x. x IN s ==> (f x == g x) (mod n))
           ==> (nproduct s f == nproduct s g) (mod n)`,
  ("@binding:100/reciprocity.ml:200:4:CONG_NPRODUCT:0", {miz|parameter n be num;
!(f:?178821->num) (g:?178821->num) (s:?178821->bool).
    (FINITE:(?178821->bool)->bool) (s:?178821->bool) /\
    (!(x:?178821).
         (x:?178821) IN (s:?178821->bool)
         ==> ((f:?178821->num) (x:?178821) ==
              (g:?178821->num) (x:?178821))
             ((num_mod:num->num->num->bool) (n:num)))
    ==> ((nproduct:(?178821->bool)->(?178821->num)->num)
         (s:?178821->bool)
         (f:?178821->num) ==
         (nproduct:(?178821->bool)->(?178821->num)->num)
         (s:?178821->bool)
         (g:?178821->num))
        ((num_mod:num->num->num->bool) (n:num)) [1]
proof
  ((neutral:(num->num->num)->num) ((*):num->num->num) ==
   (neutral:(num->num->num)->num) ((*):num->num->num))
  ((num_mod:num->num->num->bool) (n:num)) /\
  (!(x1:num) (y1:num) (x2:num) (y2:num).
       ((x1:num) == (x2:num)) ((num_mod:num->num->num->bool) (n:num)) /\
       ((y1:num) == (y2:num)) ((num_mod:num->num->num->bool) (n:num))
       ==> ((x1:num) * (y1:num) == (x2:num) * (y2:num))
           ((num_mod:num->num->num->bool) (n:num))) [2]
    by SIMP_TAC [CONG_REFL; CONG_MULT];
  !(f:?178821->num) (g:?178821->num) (s:?178821->bool).
      (FINITE:(?178821->bool)->bool) (s:?178821->bool) /\
      (!(x:?178821).
           (x:?178821) IN (s:?178821->bool)
           ==> ((f:?178821->num) (x:?178821) ==
                (g:?178821->num) (x:?178821))
               ((num_mod:num->num->num->bool) (n:num)))
      ==> ((iterate:(num->num->num)->(?178821->bool)->(?178821->num)->num)
           ((*):num->num->num)
           (s:?178821->bool)
           (f:?178821->num) ==
           (iterate:(num->num->num)->(?178821->bool)->(?178821->num)->num)
           ((*):num->num->num)
           (s:?178821->bool)
           (g:?178821->num))
          ((num_mod:num->num->num->bool) (n:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (MATCH_MP ITERATE_RELATED MONOIDAL_MUL)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nproduct]),3;
|miz}));;

let NPRODUCT_DELTA_CONST = Miz3_inline.prove
 (`!c s. FINITE s
         ==> nproduct s (\x. if p(x) then c else 1) =
             c EXP (CARD {x | x IN s /\ p(x)})`,
  ("@binding:100/reciprocity.ml:207:4:NPRODUCT_DELTA_CONST:0", {miz|parameter p be ?178996->bool;
!(c:num) (s:?178996->bool).
    (FINITE:(?178996->bool)->bool) (s:?178996->bool)
    ==> (nproduct:(?178996->bool)->(?178996->num)->num)
        (s:?178996->bool)
        (\(x:?178996).
             if (p:?178996->bool) (x:?178996) then (c:num) else 1) =
        (c:num) EXP
        (CARD:(?178996->bool)->num)
        {(x:?178996) | (x:?178996) IN (s:?178996->bool) /\
                       (p:?178996->bool) (x:?178996)} [1]
proof
  let c be num;
  (((!) :(?178996->bool)->bool)
   (\(x :?178996).
    (((!) :((?178996->bool)->bool)->bool)
     (\(s :?178996->bool).
      ((((==>) :bool->bool->bool)
        ((FINITE :(?178996->bool)->bool) (s :?178996->bool)))
       ((((==>) :bool->bool->bool)
         (((~) :bool->bool)
          ((((IN) :?178996->(?178996->bool)->bool) (x :?178996))
           (s :?178996->bool))))
        ((((==>) :bool->bool->bool)
          ((((=) :num->num->bool)
            (((nproduct :(?178996->bool)->(?178996->num)->num)
              (s :?178996->bool))
             (\(x :?178996).
              ((((COND :bool->num->num->num)
                 ((p :?178996->bool) (x :?178996))) (c :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
           ((((EXP) :num->num->num) (c :num))
            ((CARD :(?178996->bool)->num)
             ((GSPEC :(?178996->bool)->?178996->bool)
              (\(v :?178996).
               (((?) :(?178996->bool)->bool)
                (\(x :?178996).
                 ((((SETSPEC :?178996->bool->?178996->bool)
                    (v :?178996))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :?178996->(?178996->bool)->bool)
                       (x :?178996)) (s :?178996->bool)))
                    ((p :?178996->bool) (x :?178996)))) (x :?178996))))))))))
         ((((=) :num->num->bool)
           ((((*) :num->num->num)
             ((((COND :bool->num->num->num)
                ((p :?178996->bool) (x :?178996))) (c :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            ((((EXP) :num->num->num) (c :num))
             ((CARD :(?178996->bool)->num)
              ((GSPEC :(?178996->bool)->?178996->bool)
               (\(v :?178996).
                (((?) :(?178996->bool)->bool)
                 (\(x :?178996).
                  ((((SETSPEC :?178996->bool->?178996->bool)
                     (v :?178996))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :?178996->(?178996->bool)->bool)
                        (x :?178996)) (s :?178996->bool)))
                     ((p :?178996->bool) (x :?178996)))) (x :?178996))))))))))
          ((((EXP) :num->num->num) (c :num))
           ((CARD :(?178996->bool)->num)
            ((((COND :bool->(?178996->bool)->(?178996->bool)->?178996->bool)
               ((p :?178996->bool) (x :?178996)))
              ((((INSERT) :?178996->(?178996->bool)->?178996->bool)
                (x :?178996))
               ((GSPEC :(?178996->bool)->?178996->bool)
                (\(v :?178996).
                 (((?) :(?178996->bool)->bool)
                  (\(x' :?178996).
                   ((((SETSPEC :?178996->bool->?178996->bool)
                      (v :?178996))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :?178996->(?178996->bool)->bool)
                         (x' :?178996)) (s :?178996->bool)))
                      ((p :?178996->bool) (x' :?178996))))
                    (x' :?178996))))))))
             ((GSPEC :(?178996->bool)->?178996->bool)
              (\(v :?178996).
               (((?) :(?178996->bool)->bool)
                (\(x' :?178996).
                 ((((SETSPEC :?178996->bool->?178996->bool)
                    (v :?178996))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :?178996->(?178996->bool)->bool)
                       (x' :?178996)) (s :?178996->bool)))
                    ((p :?178996->bool) (x' :?178996)))) (x' :?178996))))))))))))))))) [2]
  proof
    let x be ?178996;
    let s be ?178996->bool;
    assume (FINITE:(?178996->bool)->bool) (s:?178996->bool) [3];
    assume ~((x:?178996) IN (s:?178996->bool)) [4];
    assume (nproduct:(?178996->bool)->(?178996->num)->num)
           (s:?178996->bool)
           (\(x:?178996).
                if (p:?178996->bool) (x:?178996) then (c:num) else 1) =
           (c:num) EXP
           (CARD:(?178996->bool)->num)
           {(x:?178996) | (x:?178996) IN (s:?178996->bool) /\
                          (p:?178996->bool) (x:?178996)} [5];
    ((((==>) :bool->bool->bool) ((p :?178996->bool) (x :?178996)))
     ((((=) :num->num->bool)
       ((((*) :num->num->num) (c :num))
        ((((EXP) :num->num->num) (c :num))
         ((CARD :(?178996->bool)->num)
          ((GSPEC :(?178996->bool)->?178996->bool)
           (\(v :?178996).
            (((?) :(?178996->bool)->bool)
             (\(x :?178996).
              ((((SETSPEC :?178996->bool->?178996->bool) (v :?178996))
                ((((/\) :bool->bool->bool)
                  ((((IN) :?178996->(?178996->bool)->bool)
                    (x :?178996)) (s :?178996->bool)))
                 ((p :?178996->bool) (x :?178996)))) (x :?178996))))))))))
      ((((EXP) :num->num->num) (c :num))
       ((CARD :(?178996->bool)->num)
        ((((COND :bool->(?178996->bool)->(?178996->bool)->?178996->bool)
           (T :bool))
          ((((INSERT) :?178996->(?178996->bool)->?178996->bool)
            (x :?178996))
           ((GSPEC :(?178996->bool)->?178996->bool)
            (\(v :?178996).
             (((?) :(?178996->bool)->bool)
              (\(x' :?178996).
               ((((SETSPEC :?178996->bool->?178996->bool) (v :?178996))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :?178996->(?178996->bool)->bool)
                     (x' :?178996)) (s :?178996->bool)))
                  ((p :?178996->bool) (x' :?178996)))) (x' :?178996))))))))
         ((GSPEC :(?178996->bool)->?178996->bool)
          (\(v :?178996).
           (((?) :(?178996->bool)->bool)
            (\(x' :?178996).
             ((((SETSPEC :?178996->bool->?178996->bool) (v :?178996))
               ((((/\) :bool->bool->bool)
                 ((((IN) :?178996->(?178996->bool)->bool)
                   (x' :?178996)) (s :?178996->bool)))
                ((p :?178996->bool) (x' :?178996)))) (x' :?178996))))))))))) [6]
    proof
      assume (p:?178996->bool) (x:?178996) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (exec_tactic "let lemma1 =\n  prove\n    ((parse_term\n        \"{x | x IN a INSERT s /\\\\ p(x)} =\\n     if p(a) then a INSERT {x | x IN s /\\\\ p(x)}\\n     else {x | x IN s /\\\\ p(x)}\"),\n      (then_\n         (then_ COND_CASES_TAC\n            (ASM_REWRITE_TAC [EXTENSION; IN_INSERT; IN_ELIM_THM]))\n         (ASM_MESON_TAC [])))\nand lemma2 =\n  prove\n    ((parse_term \"FINITE s ==> FINITE {x | x IN s /\\\\ p(x)}\"),\n      (then_\n         (MATCH_MP_TAC\n            (ONCE_REWRITE_RULE\n               [TAUT (parse_term \"a /\\\\ b ==> c <=> b ==> a ==> c\")]\n               FINITE_SUBSET)) (SIMP_TAC [SUBSET; IN_ELIM_THM]))) in\nASM_SIMP_TAC [CARD_CLAUSES; IN_ELIM_THM; lemma2; EXP; MULT_CLAUSES]"),5,4,3,7;
    ((((==>) :bool->bool->bool)
    (((~) :bool->bool) ((p :?178996->bool) (x :?178996))))
    ((((=) :num->num->bool)
    ((((*) :num->num->num) ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
    ((((EXP) :num->num->num) (c :num))
    ((CARD :(?178996->bool)->num)
    ((GSPEC :(?178996->bool)->?178996->bool)
    (\(v :?178996).
    (((?) :(?178996->bool)->bool)
    (\(x :?178996).
    ((((SETSPEC :?178996->bool->?178996->bool) (v :?178996))
      ((((/\) :bool->bool->bool)
        ((((IN) :?178996->(?178996->bool)->bool) (x :?178996))
         (s :?178996->bool))) ((p :?178996->bool) (x :?178996))))
     (x :?178996))))))))))
    ((((EXP) :num->num->num) (c :num))
    ((CARD :(?178996->bool)->num)
    ((((COND :bool->(?178996->bool)->(?178996->bool)->?178996->bool)
    (F :bool))
    ((((INSERT) :?178996->(?178996->bool)->?178996->bool) (x :?178996))
    ((GSPEC :(?178996->bool)->?178996->bool)
    (\(v :?178996).
    (((?) :(?178996->bool)->bool)
    (\(x' :?178996).
     ((((SETSPEC :?178996->bool->?178996->bool) (v :?178996))
       ((((/\) :bool->bool->bool)
         ((((IN) :?178996->(?178996->bool)->bool) (x' :?178996))
          (s :?178996->bool))) ((p :?178996->bool) (x' :?178996))))
      (x' :?178996))))))))
    ((GSPEC :(?178996->bool)->?178996->bool)
    (\(v :?178996).
    (((?) :(?178996->bool)->bool)
    (\(x' :?178996).
    ((((SETSPEC :?178996->bool->?178996->bool) (v :?178996))
     ((((/\) :bool->bool->bool)
       ((((IN) :?178996->(?178996->bool)->bool) (x' :?178996))
        (s :?178996->bool))) ((p :?178996->bool) (x' :?178996))))
    (x' :?178996))))))))))) [8]
    proof
      assume ~(p:?178996->bool) (x:?178996) [9];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (exec_tactic "let lemma1 =\n  prove\n    ((parse_term\n        \"{x | x IN a INSERT s /\\\\ p(x)} =\\n     if p(a) then a INSERT {x | x IN s /\\\\ p(x)}\\n     else {x | x IN s /\\\\ p(x)}\"),\n      (then_\n         (then_ COND_CASES_TAC\n            (ASM_REWRITE_TAC [EXTENSION; IN_INSERT; IN_ELIM_THM]))\n         (ASM_MESON_TAC [])))\nand lemma2 =\n  prove\n    ((parse_term \"FINITE s ==> FINITE {x | x IN s /\\\\ p(x)}\"),\n      (then_\n         (MATCH_MP_TAC\n            (ONCE_REWRITE_RULE\n               [TAUT (parse_term \"a /\\\\ b ==> c <=> b ==> a ==> c\")]\n               FINITE_SUBSET)) (SIMP_TAC [SUBSET; IN_ELIM_THM]))) in\nASM_SIMP_TAC [CARD_CLAUSES; IN_ELIM_THM; lemma2; EXP; MULT_CLAUSES]"),5,4,3,9;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),5,4,3,6,8;
  (((!) :(?178996->bool)->bool)
   (\(x :?178996).
    (((!) :((?178996->bool)->bool)->bool)
     (\(s :?178996->bool).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((=) :num->num->bool)
            (((nproduct :(?178996->bool)->(?178996->num)->num)
              (s :?178996->bool))
             (\(x :?178996).
              ((((COND :bool->num->num->num)
                 ((p :?178996->bool) (x :?178996))) (c :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
           ((((EXP) :num->num->num) (c :num))
            ((CARD :(?178996->bool)->num)
             ((GSPEC :(?178996->bool)->?178996->bool)
              (\(v :?178996).
               (((?) :(?178996->bool)->bool)
                (\(x :?178996).
                 ((((SETSPEC :?178996->bool->?178996->bool)
                    (v :?178996))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :?178996->(?178996->bool)->bool)
                       (x :?178996)) (s :?178996->bool)))
                    ((p :?178996->bool) (x :?178996)))) (x :?178996))))))))))
         ((((/\) :bool->bool->bool)
           (((~) :bool->bool)
            ((((IN) :?178996->(?178996->bool)->bool) (x :?178996))
             (s :?178996->bool))))
          ((FINITE :(?178996->bool)->bool) (s :?178996->bool)))))
       ((((=) :num->num->bool)
         ((((*) :num->num->num)
           ((((COND :bool->num->num->num)
              ((p :?178996->bool) (x :?178996))) (c :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((((EXP) :num->num->num) (c :num))
           ((CARD :(?178996->bool)->num)
            ((GSPEC :(?178996->bool)->?178996->bool)
             (\(v :?178996).
              (((?) :(?178996->bool)->bool)
               (\(x :?178996).
                ((((SETSPEC :?178996->bool->?178996->bool)
                   (v :?178996))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :?178996->(?178996->bool)->bool)
                      (x :?178996)) (s :?178996->bool)))
                   ((p :?178996->bool) (x :?178996)))) (x :?178996))))))))))
        ((((EXP) :num->num->num) (c :num))
         ((CARD :(?178996->bool)->num)
          ((((COND :bool->(?178996->bool)->(?178996->bool)->?178996->bool)
             ((p :?178996->bool) (x :?178996)))
            ((((INSERT) :?178996->(?178996->bool)->?178996->bool)
              (x :?178996))
             ((GSPEC :(?178996->bool)->?178996->bool)
              (\(v :?178996).
               (((?) :(?178996->bool)->bool)
                (\(x' :?178996).
                 ((((SETSPEC :?178996->bool->?178996->bool)
                    (v :?178996))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :?178996->(?178996->bool)->bool)
                       (x' :?178996)) (s :?178996->bool)))
                    ((p :?178996->bool) (x' :?178996)))) (x' :?178996))))))))
           ((GSPEC :(?178996->bool)->?178996->bool)
            (\(v :?178996).
             (((?) :(?178996->bool)->bool)
              (\(x' :?178996).
               ((((SETSPEC :?178996->bool->?178996->bool) (v :?178996))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :?178996->(?178996->bool)->bool)
                     (x' :?178996)) (s :?178996->bool)))
                  ((p :?178996->bool) (x' :?178996)))) (x' :?178996))))))))))))))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  (nproduct:(?178996->bool)->(?178996->num)->num) {}
  (\(x:?178996). if (p:?178996->bool) (x:?178996) then (c:num) else 1) =
  (c:num) EXP
  (CARD:(?178996->bool)->num)
  {(x:?178996) | (x:?178996) IN {} /\ (p:?178996->bool) (x:?178996)} /\
  (!(x:?178996) (s:?178996->bool).
       (nproduct:(?178996->bool)->(?178996->num)->num)
       (s:?178996->bool)
       (\(x:?178996).
            if (p:?178996->bool) (x:?178996) then (c:num) else 1) =
       (c:num) EXP
       (CARD:(?178996->bool)->num)
       {(x:?178996) | (x:?178996) IN (s:?178996->bool) /\
                      (p:?178996->bool) (x:?178996)} /\
       ~((x:?178996) IN (s:?178996->bool)) /\
       (FINITE:(?178996->bool)->bool) (s:?178996->bool)
       ==> (nproduct:(?178996->bool)->(?178996->num)->num)
           ((x:?178996) INSERT (s:?178996->bool))
           (\(x:?178996).
                if (p:?178996->bool) (x:?178996) then (c:num) else 1) =
           (c:num) EXP
           (CARD:(?178996->bool)->num)
           {(x':?178996) | (x':?178996) IN
                           (x:?178996) INSERT (s:?178996->bool) /\
                           (p:?178996->bool) (x':?178996)}) [11]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma1 =\n  prove\n    ((parse_term\n        \"{x | x IN a INSERT s /\\\\ p(x)} =\\n     if p(a) then a INSERT {x | x IN s /\\\\ p(x)}\\n     else {x | x IN s /\\\\ p(x)}\"),\n      (then_\n         (then_ COND_CASES_TAC\n            (ASM_REWRITE_TAC [EXTENSION; IN_INSERT; IN_ELIM_THM]))\n         (ASM_MESON_TAC [])))\nand lemma2 =\n  prove\n    ((parse_term \"FINITE s ==> FINITE {x | x IN s /\\\\ p(x)}\"),\n      (then_\n         (MATCH_MP_TAC\n            (ONCE_REWRITE_RULE\n               [TAUT (parse_term \"a /\\\\ b ==> c <=> b ==> a ==> c\")]\n               FINITE_SUBSET)) (SIMP_TAC [SUBSET; IN_ELIM_THM]))) in\nSIMP_TAC\n  [NPRODUCT_CLAUSES;\n  CARD_CLAUSES;\n  EXP;\n  NOT_IN_EMPTY;\n  SET_RULE (parse_term \"{x | F} = {}\");\n  lemma1]"),10;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),11;
|miz}));;

let COPRIME_NPRODUCT = Miz3_inline.prove
 (`!f p s. FINITE s /\ (!x. x IN s ==> coprime(p,f x))
           ==> coprime(p,nproduct s f)`,
  ("@binding:100/reciprocity.ml:228:4:COPRIME_NPRODUCT:0", {miz|!(f:?179040->num) (p:num) (s:?179040->bool).
    (FINITE:(?179040->bool)->bool) (s:?179040->bool) /\
    (!(x:?179040).
         (x:?179040) IN (s:?179040->bool)
         ==> (num_coprime:num#num->bool)
             ((p:num),(f:?179040->num) (x:?179040)))
    ==> (num_coprime:num#num->bool)
        ((p:num),
         (nproduct:(?179040->bool)->(?179040->num)->num)
         (s:?179040->bool)
         (f:?179040->num)) [1]
proof
  let f be ?179040->num;
  !(p:num) (s:?179040->bool).
      (FINITE:(?179040->bool)->bool) (s:?179040->bool) /\
      (!(x:?179040).
           (x:?179040) IN (s:?179040->bool)
           ==> (num_coprime:num#num->bool)
               ((p:num),(f:?179040->num) (x:?179040)))
      ==> (num_coprime:num#num->bool)
          ((p:num),
           (nproduct:(?179040->bool)->(?179040->num)->num)
           (s:?179040->bool)
           (f:?179040->num)) [2]
  proof
    let p be num;
    ((!(x:?179040).
    (x:?179040) IN {}
    ==> (num_coprime:num#num->bool) ((p:num),(f:?179040->num) (x:?179040)))
    ==> (num_coprime:num#num->bool)
    ((p:num),
    (nproduct:(?179040->bool)->(?179040->num)->num) {} (f:?179040->num))) /\
    (!(x:?179040) (s:?179040->bool).
    ((!(x:?179040).
     (x:?179040) IN (s:?179040->bool)
     ==> (num_coprime:num#num->bool)
         ((p:num),(f:?179040->num) (x:?179040)))
    ==> (num_coprime:num#num->bool)
    ((p:num),
     (nproduct:(?179040->bool)->(?179040->num)->num) (s:?179040->bool)
     (f:?179040->num))) /\
    ~((x:?179040) IN (s:?179040->bool)) /\
    (FINITE:(?179040->bool)->bool) (s:?179040->bool)
    ==> (!(x':?179040).
        (x':?179040) IN (x:?179040) INSERT (s:?179040->bool)
        ==> (num_coprime:num#num->bool)
            ((p:num),(f:?179040->num) (x':?179040)))
    ==> (num_coprime:num#num->bool)
    ((p:num),
    (nproduct:(?179040->bool)->(?179040->num)->num)
    ((x:?179040) INSERT (s:?179040->bool))
    (f:?179040->num))) [3]
      by SIMP_TAC [NPRODUCT_CLAUSES; COPRIME_1; IN_INSERT; COPRIME_MUL];
    !(s:?179040->bool).
        (FINITE:(?179040->bool)->bool) (s:?179040->bool)
        ==> (!(x:?179040).
                 (x:?179040) IN (s:?179040->bool)
                 ==> (num_coprime:num#num->bool)
                     ((p:num),(f:?179040->num) (x:?179040)))
        ==> (num_coprime:num#num->bool)
            ((p:num),
             (nproduct:(?179040->bool)->(?179040->num)->num)
             (s:?179040->bool)
             (f:?179040->num)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Factorial in terms of products.                                           *)
(* ------------------------------------------------------------------------- *)

let FACT_NPRODUCT = Miz3_inline.prove
 (`!n. FACT(n) = nproduct(1..n) (\i. i)`,
  ("@binding:100/reciprocity.ml:239:4:FACT_NPRODUCT:0", {miz|!(n:num).
    (FACT:num->num) (n:num) =
    (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num). (i:num)) [1]
proof
  (FACT:num->num) 0 =
  (nproduct:(num->bool)->(num->num)->num) (1..0) (\(i:num). (i:num)) [2]
    by REWRITE_TAC [FACT; NUMSEG_CLAUSES; ARITH; NPRODUCT_CLAUSES];
  !(n:num).
      (FACT:num->num) (n:num) =
      (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
      (\(i:num). (i:num))
      ==> (FACT:num->num) ((SUC:num->num) (n:num)) =
          (nproduct:(num->bool)->(num->num)->num)
          (1..(SUC:num->num) (n:num))
          (\(i:num). (i:num)) [3]
  proof
    let n be num;
    assume (FACT:num->num) (n:num) =
           (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
           (\(i:num). (i:num)) [4];
    (SUC:num->num) (n:num) *
    (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num). (i:num)) =
    (if 1 <= (SUC:num->num) (n:num) /\
        (SUC:num->num) (n:num) <= (n:num)
     then (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
          (\(i:num). (i:num))
     else (SUC:num->num) (n:num) *
          (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
          (\(i:num). (i:num))) [5]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),4;
    (SUC:num->num) (n:num) *
    (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num). (i:num)) =
    (if (SUC:num->num) (n:num) IN 1..(n:num)
     then (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
          (\(i:num). (i:num))
     else (SUC:num->num) (n:num) *
          (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
          (\(i:num). (i:num))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_NUMSEG]),4,5;
    (SUC:num->num) (n:num) * (FACT:num->num) (n:num) =
    (nproduct:(num->bool)->(num->num)->num)
    (if 1 <= (SUC:num->num) (n:num)
     then (SUC:num->num) (n:num) INSERT (1..(n:num))
     else 1..(n:num))
    (\(i:num). (i:num)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "1 <= SUC n"); NPRODUCT_CLAUSES; FINITE_NUMSEG]),4,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FACT; NUMSEG_CLAUSES; ARITH; NPRODUCT_CLAUSES]),4,7;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* General "pairing up" theorem for products.                                *)
(* ------------------------------------------------------------------------- *)

let NPRODUCT_PAIRUP_INDUCT = Miz3_inline.prove
 (`!f r n s k. s HAS_SIZE (2 * n) /\
               (!x:A. x IN s ==> ?!y. y IN s /\ ~(y = x) /\
                                      (f(x) * f(y) == k) (mod r))
               ==> (nproduct s f == k EXP n) (mod r)`,
  ("@binding:100/reciprocity.ml:250:4:NPRODUCT_PAIRUP_INDUCT:0", {miz|!(f:A->num) (r:num) (n:num) (s:A->bool) 
    (k:num).
    (s:A->bool) HAS_SIZE 2 * (n:num) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (?!(y:A).
                  (y:A) IN (s:A->bool) /\
                  ~((y:A) = (x:A)) /\
                  ((f:A->num) (x:A) * (f:A->num) (y:A) == (k:num))
                  ((num_mod:num->num->num->bool) (r:num))))
    ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) ==
         (k:num) EXP (n:num))
        ((num_mod:num->num->num->bool) (r:num)) [1]
proof
  let f be A->num;
  !(r:num) (n:num) (s:A->bool) 
      (k:num).
      (s:A->bool) HAS_SIZE 2 * (n:num) /\
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> (?!(y:A).
                    (y:A) IN (s:A->bool) /\
                    ~((y:A) = (x:A)) /\
                    ((f:A->num) (x:A) * (f:A->num) (y:A) == (k:num))
                    ((num_mod:num->num->num->bool) (r:num))))
      ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) ==
           (k:num) EXP (n:num))
          ((num_mod:num->num->num->bool) (r:num)) [2]
  proof
    let r be num;
    !(n:num).
        (!(m:num).
             (m:num) < (n:num)
             ==> (!(s:A->bool) (k:num).
                      (s:A->bool) HAS_SIZE 2 * (m:num) /\
                      (!(x:A).
                           (x:A) IN (s:A->bool)
                           ==> (?!(y:A).
                                (y:A) IN (s:A->bool) /\
                                ~
                                ((y:A) = (x:A)) /\
                                ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                (k:num))
                                ((num_mod:num->num->num->bool) (r:num))))
                      ==> ((nproduct:(A->bool)->(A->num)->num)
                           (s:A->bool)
                           (f:A->num) ==
                           (k:num) EXP (m:num))
                          ((num_mod:num->num->num->bool) (r:num))))
        ==> (!(s:A->bool) (k:num).
                 (s:A->bool) HAS_SIZE 2 * (n:num) /\
                 (!(x:A).
                      (x:A) IN (s:A->bool)
                      ==> (?!(y:A).
                               (y:A) IN (s:A->bool) /\
                               ~((y:A) = (x:A)) /\
                               ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                (k:num))
                               ((num_mod:num->num->num->bool) (r:num))))
                 ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                      (f:A->num) ==
                      (k:num) EXP (n:num))
                     ((num_mod:num->num->num->bool) (r:num))) [3]
    proof
      let n be num;
      (!(m:num).
           (m:num) < (n:num)
           ==> (!(s:A->bool) (k:num).
                    (s:A->bool) HAS_SIZE 2 * (m:num) /\
                    (!(x:A).
                         (x:A) IN (s:A->bool)
                         ==> (?!(y:A).
                                  (y:A) IN (s:A->bool) /\
                                  ~
                                  ((y:A) = (x:A)) /\
                                  ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                  (k:num))
                                  (
                                  (num_mod:num->num->num->bool)
                                  (r:num))))
                    ==> ((nproduct:(A->bool)->(A->num)->num)
                         (s:A->bool)
                         (f:A->num) ==
                         (k:num) EXP (m:num))
                        ((num_mod:num->num->num->bool) (r:num))))
      ==> (!(s:A->bool) (k:num).
               (s:A->bool) HAS_SIZE 2 * (n:num) /\
               (!(x:A).
                    (x:A) IN (s:A->bool)
                    ==> (?!(y:A).
                             (y:A) IN (s:A->bool) /\
                             ~((y:A) = (x:A)) /\
                             ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                              (k:num))
                             ((num_mod:num->num->num->bool) (r:num))))
               ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                    (f:A->num) ==
                    (k:num) EXP (n:num))
                   ((num_mod:num->num->num->bool) (r:num))) [4]
      proof
        assume !(m:num).
                   (m:num) < (n:num)
                   ==> (!(s:A->bool) (k:num).
                            (s:A->bool) HAS_SIZE 2 * (m:num) /\
                            (!(x:A).
                                 (x:A) IN (s:A->bool)
                                 ==> (?!(y:A).
                                          (y:A) IN (s:A->bool) /\
                                          ~((y:A) = (x:A)) /\
                                          ((f:A->num) (x:A) *
                                           (f:A->num) (y:A) ==
                                           (k:num))
                                          ((num_mod:num->num->num->bool)
                                          (r:num))))
                            ==> ((nproduct:(A->bool)->(A->num)->num)
                                 (s:A->bool)
                                 (f:A->num) ==
                                 (k:num) EXP (m:num))
                                ((num_mod:num->num->num->bool) (r:num))) [5];
        !(s:A->bool) (k:num).
            (s:A->bool) HAS_SIZE 2 * (n:num) /\
            (!(x:A).
                 (x:A) IN (s:A->bool)
                 ==> (?!(y:A).
                          (y:A) IN (s:A->bool) /\
                          ~((y:A) = (x:A)) /\
                          ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                           (k:num))
                          ((num_mod:num->num->num->bool) (r:num))))
            ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                 (f:A->num) ==
                 (k:num) EXP (n:num))
                ((num_mod:num->num->num->bool) (r:num)) [6]
        proof
          let s be A->bool;
          !(k:num).
              (s:A->bool) HAS_SIZE 2 * (n:num) /\
              (!(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (?!(y:A).
                            (y:A) IN (s:A->bool) /\
                            ~((y:A) = (x:A)) /\
                            ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                             (k:num))
                            ((num_mod:num->num->num->bool) (r:num))))
              ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (f:A->num) ==
                   (k:num) EXP (n:num))
                  ((num_mod:num->num->num->bool) (r:num)) [7]
          proof
            let k be num;
            (n:num) = 0
            ==> (s:A->bool) HAS_SIZE 2 * (n:num) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (?!(y:A).
                              (y:A) IN (s:A->bool) /\
                              ~((y:A) = (x:A)) /\
                              ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                               (k:num))
                              ((num_mod:num->num->num->bool) (r:num))))
            ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                 (f:A->num) ==
                 (k:num) EXP (n:num))
                ((num_mod:num->num->num->bool) (r:num)) [8]
            proof
              assume (n:num) = 0 [9];
            qed
              by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [MULT_CLAUSES; HAS_SIZE_0; NPRODUCT_CLAUSES; EXP; CONG_REFL]),5,9;
            ~((n:num) = 0)
            ==> (s:A->bool) HAS_SIZE 2 * (n:num) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (?!(y:A).
                              (y:A) IN (s:A->bool) /\
                              ~((y:A) = (x:A)) /\
                              ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                               (k:num))
                              ((num_mod:num->num->num->bool) (r:num))))
            ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                 (f:A->num) ==
                 (k:num) EXP (n:num))
                ((num_mod:num->num->num->bool) (r:num)) [10]
            proof
              assume ~((n:num) = 0) [11];
              (s:A->bool) = {}
              ==> (s:A->bool) HAS_SIZE 2 * (n:num) /\
                  (!(x:A).
                       (x:A) IN (s:A->bool)
                       ==> (?!(y:A).
                                (y:A) IN (s:A->bool) /\
                                ~((y:A) = (x:A)) /\
                                ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                 (k:num))
                                ((num_mod:num->num->num->bool) (r:num))))
              ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (f:A->num) ==
                   (k:num) EXP (n:num))
                  ((num_mod:num->num->num->bool) (r:num)) [12]
              proof
                assume (s:A->bool) = {} [13];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [HAS_SIZE_0; ARITH_RULE (parse_term "2 * n = 0 <=> n = 0"); HAS_SIZE]),5,11,13;
              ~((s:A->bool) = {})
              ==> (s:A->bool) HAS_SIZE 2 * (n:num) /\
                  (!(x:A).
                       (x:A) IN (s:A->bool)
                       ==> (?!(y:A).
                                (y:A) IN (s:A->bool) /\
                                ~((y:A) = (x:A)) /\
                                ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                 (k:num))
                                ((num_mod:num->num->num->bool) (r:num))))
              ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (f:A->num) ==
                   (k:num) EXP (n:num))
                  ((num_mod:num->num->num->bool) (r:num)) [14]
              proof
                assume ~((s:A->bool) = {}) [15];
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (?!(y:A).
                              (y:A) IN (s:A->bool) /\
                              ~((y:A) = (x:A)) /\
                              ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                               (k:num))
                              ((num_mod:num->num->num->bool) (r:num))))
                ==> (s:A->bool) HAS_SIZE 2 * (n:num)
                ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                     (f:A->num) ==
                     (k:num) EXP (n:num))
                    ((num_mod:num->num->num->bool) (r:num)) [16]
                proof
                  assume !(x:A).
                             (x:A) IN (s:A->bool)
                             ==> (?!(y:A).
                                      (y:A) IN (s:A->bool) /\
                                      ~((y:A) = (x:A)) /\
                                      ((f:A->num) (x:A) *
                                       (f:A->num) (y:A) ==
                                       (k:num))
                                      ((num_mod:num->num->num->bool)
                                      (r:num))) [17];
                  assume (s:A->bool) HAS_SIZE 2 * (n:num) [18];
                  !(a:A).
                      (a:A) IN (s:A->bool)
                      ==> ((nproduct:(A->bool)->(A->num)->num)
                           (s:A->bool)
                           (f:A->num) ==
                           (k:num) EXP (n:num))
                          ((num_mod:num->num->num->bool) (r:num)) [19]
                  proof
                    let a be A;
                    assume (a:A) IN (s:A->bool) [20];
                    !(b:A).
                        (!(y':A).
                             (y':A) IN (s:A->bool) /\
                             ~((y':A) = (a:A)) /\
                             ((f:A->num) (a:A) * (f:A->num) (y':A) ==
                              (k:num))
                             ((num_mod:num->num->num->bool) (r:num))
                             ==> (y':A) = (b:A))
                        ==> ((f:A->num) (a:A) * (f:A->num) (b:A) ==
                             (k:num))
                            ((num_mod:num->num->num->bool) (r:num))
                        ==> ~((b:A) = (a:A))
                        ==> (b:A) IN (s:A->bool)
                        ==> (!(s:A->bool) (k:num).
                                 (s:A->bool) HAS_SIZE 2 * ((n:num) - 1) /\
                                 (!(x:A).
                                      (x:A) IN (s:A->bool)
                                      ==> (?(y:A).
                                               ((y:A) IN (s:A->bool) /\
                                                ~
                                                ((y:A) = (x:A)) /\
                                                ((f:A->num) (x:A) *
                                                (f:A->num) (y:A) ==
                                                (k:num))
                                                (
                                                (num_mod:num->num->num->bool)
                                                (r:num))) /\
                                               (!(y':A).
                                                (y':A) IN (s:A->bool) /\
                                                ~
                                                ((y':A) = (x:A)) /\
                                                ((f:A->num) (x:A) *
                                                (f:A->num) (y':A) ==
                                                (k:num))
                                                (
                                                (num_mod:num->num->num->bool)
                                                (r:num))
                                                ==> 
                                                (y':A) = (y:A))))
                                 ==> ((nproduct:(A->bool)->(A->num)->num)
                                      (s:A->bool)
                                      (f:A->num) ==
                                      (k:num) EXP ((n:num) - 1))
                                     ((num_mod:num->num->num->bool)
                                     (r:num)))
                        ==> ((nproduct:(A->bool)->(A->num)->num)
                             (s:A->bool)
                             (f:A->num) ==
                             (k:num) EXP (n:num))
                            ((num_mod:num->num->num->bool) (r:num)) [21]
                    proof
                      let b be A;
                      assume !(y':A).
                                 (y':A) IN (s:A->bool) /\
                                 ~((y':A) = (a:A)) /\
                                 ((f:A->num) (a:A) * (f:A->num) (y':A) ==
                                  (k:num))
                                 ((num_mod:num->num->num->bool)
                                 (r:num))
                                 ==> (y':A) = (b:A) [22];
                      assume ((f:A->num) (a:A) * (f:A->num) (b:A) ==
                              (k:num))
                             ((num_mod:num->num->num->bool) (r:num)) [23];
                      assume ~((b:A) = (a:A)) [24];
                      assume (b:A) IN (s:A->bool) [25];
                      (s:A->bool) =
                      (a:A) INSERT
                      (b:A) INSERT
                      ((s:A->bool) DELETE (a:A) DELETE (b:A)) [26]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),11,18,17,20,25,24,23,22;
                      (a:A) INSERT
                      (b:A) INSERT
                      ((s:A->bool) DELETE (a:A) DELETE (b:A)) =
                      (s:A->bool)
                      ==> ((s:A->bool) DELETE (a:A) DELETE (b:A) HAS_SIZE
                           2 * ((n:num) - 1) /\
                           (!(x:A).
                                (x:A) IN
                                (s:A->bool) DELETE (a:A) DELETE (b:A)
                                ==> (?(y:A).
                                         ((y:A) IN
                                          (s:A->bool) DELETE
                                          (a:A) DELETE
                                          (b:A) /\
                                          ~((y:A) = (x:A)) /\
                                          ((f:A->num) (x:A) *
                                           (f:A->num) (y:A) ==
                                           (k:num))
                                          ((num_mod:num->num->num->bool)
                                          (r:num))) /\
                                         (!(y':A).
                                              (y':A) IN
                                              (s:A->bool) DELETE
                                              (a:A) DELETE
                                              (b:A) /\
                                              ~((y':A) = (x:A)) /\
                                              ((f:A->num) (x:A) *
                                               (f:A->num) (y':A) ==
                                               (k:num))
                                              ((num_mod:num->num->num->bool)
                                              (r:num))
                                              ==> (y':A) = (y:A))))
                           ==> ((nproduct:(A->bool)->(A->num)->num)
                                ((s:A->bool) DELETE (a:A) DELETE (b:A))
                                (f:A->num) ==
                                (k:num) EXP ((n:num) - 1))
                               ((num_mod:num->num->num->bool) (r:num)))
                      ==> ((nproduct:(A->bool)->(A->num)->num)
                           (s:A->bool)
                           (f:A->num) ==
                           (k:num) EXP (n:num))
                          ((num_mod:num->num->num->bool) (r:num)) [27]
                      proof
                        assume (a:A) INSERT
                               (b:A) INSERT
                               ((s:A->bool) DELETE (a:A) DELETE (b:A)) =
                               (s:A->bool) [28];
                        (FINITE:(A->bool)->bool) (s:A->bool)
                        ==> (SUC:num->num)
                            ((SUC:num->num)
                            ((CARD:(A->bool)->num)
                            ((s:A->bool) DELETE (a:A) DELETE (b:A)))) =
                            2 * (n:num)
                        ==> (CARD:(A->bool)->num)
                            ((s:A->bool) DELETE (a:A) DELETE (b:A)) =
                            2 * ((n:num) - 1) [29]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),11,17,20,25,24,23,22;
                        (FINITE:(A->bool)->bool) (s:A->bool)
                        ==> (if (a:A) = (b:A)
                             then (SUC:num->num)
                                  ((CARD:(A->bool)->num)
                                  ((s:A->bool) DELETE
                                   (b:A) DELETE
                                   (b:A)))
                             else (SUC:num->num)
                                  ((SUC:num->num)
                                  ((CARD:(A->bool)->num)
                                  ((s:A->bool) DELETE
                                   (a:A) DELETE
                                   (b:A))))) =
                            2 * (n:num)
                        ==> (CARD:(A->bool)->num)
                            ((s:A->bool) DELETE (a:A) DELETE (b:A)) =
                            2 * ((n:num) - 1) [30]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,17,20,25,24,23,22,29;
                        (a:A) INSERT
                        (b:A) INSERT
                        ((s:A->bool) DELETE (a:A) DELETE (b:A)) HAS_SIZE
                        2 * (n:num)
                        ==> (s:A->bool) DELETE (a:A) DELETE (b:A) HAS_SIZE
                            2 * ((n:num) - 1) [31] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [HAS_SIZE;
  FINITE_INSERT;
  CARD_CLAUSES;
  FINITE_DELETE;
  IMP_CONJ;
  IN_DELETE;
  IN_INSERT]),11,17,20,25,24,23,22,30;
                        (s:A->bool) HAS_SIZE 2 * (n:num)
                        ==> (s:A->bool) DELETE (a:A) DELETE (b:A) HAS_SIZE
                            2 * ((n:num) - 1) [32]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [SYM th])),11,17,20,25,24,23,22,28,31;
                        (s:A->bool) DELETE (a:A) DELETE (b:A) HAS_SIZE
                        2 * ((n:num) - 1) [33]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(s:A->bool) HAS_SIZE 2 * n")),11,18,17,20,25,24,23,22,28,32;
                        !(x:A).
                            (x:A) IN
                            (s:A->bool) DELETE (a:A) DELETE (b:A)
                            ==> (?(y:A).
                                     ((y:A) IN
                                      (s:A->bool) DELETE
                                      (a:A) DELETE
                                      (b:A) /\
                                      ~((y:A) = (x:A)) /\
                                      ((f:A->num) (x:A) *
                                       (f:A->num) (y:A) ==
                                       (k:num))
                                      ((num_mod:num->num->num->bool)
                                      (r:num))) /\
                                     (!(y':A).
                                          (y':A) IN
                                          (s:A->bool) DELETE
                                          (a:A) DELETE
                                          (b:A) /\
                                          ~((y':A) = (x:A)) /\
                                          ((f:A->num) (x:A) *
                                           (f:A->num) (y':A) ==
                                           (k:num))
                                          ((num_mod:num->num->num->bool)
                                          (r:num))
                                          ==> (y':A) = (y:A))) [34]
                        proof
                          let x be A;
                          ~((x:A) = (b:A))
                          ==> ~((x:A) = (a:A))
                          ==> (x:A) IN (s:A->bool)
                          ==> (?(y:A).
                                   ((((y:A) IN (s:A->bool) /\
                                      ~((y:A) = (a:A))) /\
                                     ~((y:A) = (b:A))) /\
                                    ~((y:A) = (x:A)) /\
                                    ((f:A->num) (x:A) *
                                     (f:A->num) (y:A) ==
                                     (k:num))
                                    ((num_mod:num->num->num->bool)
                                    (r:num))) /\
                                   (!(y':A).
                                        (((y':A) IN (s:A->bool) /\
                                          ~((y':A) = (a:A))) /\
                                         ~((y':A) = (b:A))) /\
                                        ~((y':A) = (x:A)) /\
                                        ((f:A->num) (x:A) *
                                         (f:A->num) (y':A) ==
                                         (k:num))
                                        ((num_mod:num->num->num->bool)
                                        (r:num))
                                        ==> (y':A) = (y:A))) [35]
                          proof
                            assume ~((x:A) = (b:A)) [36];
                            assume ~((x:A) = (a:A)) [37];
                            assume (x:A) IN (s:A->bool) [38];
                            !(y:A).
                                ((y:A) IN (s:A->bool) /\
                                 ~((y:A) = (x:A)) /\
                                 ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                  (k:num))
                                 ((num_mod:num->num->num->bool)
                                 (r:num))) /\
                                (!(y':A).
                                     (y':A) IN (s:A->bool) /\
                                     ~((y':A) = (x:A)) /\
                                     ((f:A->num) (x:A) *
                                      (f:A->num) (y':A) ==
                                      (k:num))
                                     ((num_mod:num->num->num->bool)
                                     (r:num))
                                     ==> (y':A) = (y:A))
                                ==> ((((y:A) IN (s:A->bool) /\
                                       ~((y:A) = (a:A))) /\
                                      ~((y:A) = (b:A))) /\
                                     ~((y:A) = (x:A)) /\
                                     ((f:A->num) (x:A) *
                                      (f:A->num) (y:A) ==
                                      (k:num))
                                     ((num_mod:num->num->num->bool)
                                     (r:num))) /\
                                    (!(y':A).
                                         (((y':A) IN (s:A->bool) /\
                                           ~((y':A) = (a:A))) /\
                                          ~((y':A) = (b:A))) /\
                                         ~((y':A) = (x:A)) /\
                                         ((f:A->num) (x:A) *
                                          (f:A->num) (y':A) ==
                                          (k:num))
                                         ((num_mod:num->num->num->bool)
                                         (r:num))
                                         ==> (y':A) = (y:A)) [39]
                            proof
                              let y be A;
                              (!(y':A).
                                   (y':A) IN (s:A->bool) /\
                                   ~((y':A) = (x:A)) /\
                                   ((f:A->num) (x:A) *
                                    (f:A->num) (y':A) ==
                                    (k:num))
                                   ((num_mod:num->num->num->bool)
                                   (r:num))
                                   ==> (y':A) = (y:A))
                              ==> ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                   (k:num))
                                  ((num_mod:num->num->num->bool)
                                  (r:num))
                              ==> ~((y:A) = (x:A))
                              ==> (y:A) IN (s:A->bool)
                              ==> ((((y:A) IN (s:A->bool) /\
                                     ~((y:A) = (a:A))) /\
                                    ~((y:A) = (b:A))) /\
                                   ~((y:A) = (x:A)) /\
                                   ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                    (k:num))
                                   ((num_mod:num->num->num->bool)
                                   (r:num))) /\
                                  (!(y':A).
                                       (((y':A) IN (s:A->bool) /\
                                         ~((y':A) = (a:A))) /\
                                        ~((y':A) = (b:A))) /\
                                       ~((y':A) = (x:A)) /\
                                       ((f:A->num) (x:A) *
                                        (f:A->num) (y':A) ==
                                        (k:num))
                                       ((num_mod:num->num->num->bool)
                                       (r:num))
                                       ==> (y':A) = (y:A)) [40]
                              proof
                                assume !(y':A).
                                           (y':A) IN (s:A->bool) /\
                                           ~((y':A) = (x:A)) /\
                                           ((f:A->num) (x:A) *
                                            (f:A->num) (y':A) ==
                                            (k:num))
                                           ((num_mod:num->num->num->bool)
                                           (r:num))
                                           ==> (y':A) = (y:A) [41];
                                assume ((f:A->num) (x:A) *
                                        (f:A->num) (y:A) ==
                                        (k:num))
                                       ((num_mod:num->num->num->bool)
                                       (r:num)) [42];
                                assume ~((y:A) = (x:A)) [43];
                                assume (y:A) IN (s:A->bool) [44];
                                (!(y':A).
                                     (y':A) IN (s:A->bool) /\
                                     ~((y':A) = (x:A)) /\
                                     ((f:A->num) (x:A) *
                                      (f:A->num) (y':A) ==
                                      (k:num))
                                     ((num_mod:num->num->num->bool)
                                     (r:num))
                                     ==> (y':A) = (a:A))
                                ==> ((f:A->num) (x:A) *
                                     (f:A->num) (a:A) ==
                                     (k:num))
                                    ((num_mod:num->num->num->bool)
                                    (r:num))
                                ==> ~((a:A) = (x:A))
                                ==> (F:bool) [45]
                                proof
                                  assume !(y':A).
                                             (y':A) IN (s:A->bool) /\
                                             ~((y':A) = (x:A)) /\
                                             ((f:A->num) (x:A) *
                                              (f:A->num) (y':A) ==
                                              (k:num))
                                             ((num_mod:num->num->num->bool)
                                             (r:num))
                                             ==> (y':A) = (a:A) [46];
                                  assume ((f:A->num) (x:A) *
                                          (f:A->num) (a:A) ==
                                          (k:num))
                                         ((num_mod:num->num->num->bool)
                                         (r:num)) [47];
                                  assume ~((a:A) = (x:A)) [48];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MULT_SYM]),11,18,17,20,25,24,23,22,28,38,37,36,20,48,47,46;
                                ~((y:A) = (a:A)) [49]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),11,18,17,20,25,24,23,22,28,38,37,36,44,43,42,41,45;
                                (!(y':A).
                                     (y':A) IN (s:A->bool) /\
                                     ~((y':A) = (x:A)) /\
                                     ((f:A->num) (x:A) *
                                      (f:A->num) (y':A) ==
                                      (k:num))
                                     ((num_mod:num->num->num->bool)
                                     (r:num))
                                     ==> (y':A) = (b:A))
                                ==> ((f:A->num) (x:A) *
                                     (f:A->num) (b:A) ==
                                     (k:num))
                                    ((num_mod:num->num->num->bool)
                                    (r:num))
                                ==> ~((b:A) = (x:A))
                                ==> (F:bool) [50]
                                proof
                                  assume !(y':A).
                                             (y':A) IN (s:A->bool) /\
                                             ~((y':A) = (x:A)) /\
                                             ((f:A->num) (x:A) *
                                              (f:A->num) (y':A) ==
                                              (k:num))
                                             ((num_mod:num->num->num->bool)
                                             (r:num))
                                             ==> (y':A) = (b:A) [51];
                                  assume ((f:A->num) (x:A) *
                                          (f:A->num) (b:A) ==
                                          (k:num))
                                         ((num_mod:num->num->num->bool)
                                         (r:num)) [52];
                                  assume ~((b:A) = (x:A)) [53];
                                  (((a:A) IN (s:A->bool) /\
                                    ~((a:A) = (b:A)) /\
                                    ((f:A->num) (b:A) *
                                     (f:A->num) (a:A) ==
                                     (k:num))
                                    ((num_mod:num->num->num->bool)
                                    (r:num))) /\
                                   (x:A) IN (s:A->bool) /\
                                   ~((x:A) = (b:A)) /\
                                   ((f:A->num) (b:A) * (f:A->num) (x:A) ==
                                    (k:num))
                                   ((num_mod:num->num->num->bool)
                                   (r:num))
                                   ==> (a:A) = (x:A))
                                  ==> (F:bool) [54]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MULT_SYM]),11,18,20,25,24,23,22,28,38,37,36,25,53,52,51;
                                  ~((?(y:A).
                                         (y:A) IN (s:A->bool) /\
                                         ~((y:A) = (b:A)) /\
                                         ((f:A->num) (b:A) *
                                          (f:A->num) (y:A) ==
                                          (k:num))
                                         ((num_mod:num->num->num->bool)
                                         (r:num))) /\
                                    (!(y:A) (x':A).
                                         ((y:A) IN (s:A->bool) /\
                                          ~((y:A) = (b:A)) /\
                                          ((f:A->num) (b:A) *
                                           (f:A->num) (y:A) ==
                                           (k:num))
                                          ((num_mod:num->num->num->bool)
                                          (r:num))) /\
                                         (x':A) IN (s:A->bool) /\
                                         ~((x':A) = (b:A)) /\
                                         ((f:A->num) (b:A) *
                                          (f:A->num) (x':A) ==
                                          (k:num))
                                         ((num_mod:num->num->num->bool)
                                         (r:num))
                                         ==> (y:A) = (x':A))) [55]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPECL [parse_term "a:A"; parse_term "x:A"])) CONJUNCT2)),11,18,20,25,24,23,22,28,38,37,36,25,53,52,51,54;
                                  (?!(y:A).
                                       (y:A) IN (s:A->bool) /\
                                       ~((y:A) = (b:A)) /\
                                       ((f:A->num) (b:A) *
                                        (f:A->num) (y:A) ==
                                        (k:num))
                                       ((num_mod:num->num->num->bool)
                                       (r:num)))
                                  ==> (F:bool) [56]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE_THM]),11,18,20,25,24,23,22,28,38,37,36,25,53,52,51,55;
                                  (F:bool) [57]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (C MATCH_MP (ASSUME (parse_term "(b:A) IN s"))))),11,18,17,20,25,24,23,22,28,38,37,36,25,53,52,51,56;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),11,18,17,20,25,24,23,22,28,38,37,36,25,53,52,51,57;
                                ~((y:A) = (b:A)) [58]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),11,18,17,20,25,24,23,22,28,38,37,36,44,43,42,41,50;
                                ~((y:A) = (a:A)) /\ ~((y:A) = (b:A)) [59]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),11,18,17,20,25,24,23,22,28,38,37,36,44,43,42,41,49,58;
                                (((y:A) IN (s:A->bool) /\
                                  ~((y:A) = (a:A))) /\
                                 ~((y:A) = (b:A))) /\
                                ~((y:A) = (x:A)) /\
                                ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                 (k:num))
                                ((num_mod:num->num->num->bool) (r:num)) [60]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,18,17,20,25,24,23,22,28,38,37,36,44,43,42,41,59;
                                !(y':A).
                                    (((y':A) IN (s:A->bool) /\
                                      ~((y':A) = (a:A))) /\
                                     ~((y':A) = (b:A))) /\
                                    ~((y':A) = (x:A)) /\
                                    ((f:A->num) (x:A) *
                                     (f:A->num) (y':A) ==
                                     (k:num))
                                    ((num_mod:num->num->num->bool)
                                    (r:num))
                                    ==> (y':A) = (y:A) [61]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),11,18,17,20,25,24,23,22,28,38,37,36,44,43,42,41;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),11,18,17,20,25,24,23,22,28,38,37,36,44,43,42,41,60,61;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),11,18,17,20,25,24,23,22,28,38,37,36,40;
                            (?(y:A).
                                 ((y:A) IN (s:A->bool) /\
                                  ~((y:A) = (x:A)) /\
                                  ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                   (k:num))
                                  ((num_mod:num->num->num->bool)
                                  (r:num))) /\
                                 (!(y':A).
                                      (y':A) IN (s:A->bool) /\
                                      ~((y':A) = (x:A)) /\
                                      ((f:A->num) (x:A) *
                                       (f:A->num) (y':A) ==
                                       (k:num))
                                      ((num_mod:num->num->num->bool)
                                      (r:num))
                                      ==> (y':A) = (y:A)))
                            ==> (?(y:A).
                                     ((((y:A) IN (s:A->bool) /\
                                        ~((y:A) = (a:A))) /\
                                       ~((y:A) = (b:A))) /\
                                      ~((y:A) = (x:A)) /\
                                      ((f:A->num) (x:A) *
                                       (f:A->num) (y:A) ==
                                       (k:num))
                                      ((num_mod:num->num->num->bool)
                                      (r:num))) /\
                                     (!(y':A).
                                          (((y':A) IN (s:A->bool) /\
                                            ~((y':A) = (a:A))) /\
                                           ~((y':A) = (b:A))) /\
                                          ~((y':A) = (x:A)) /\
                                          ((f:A->num) (x:A) *
                                           (f:A->num) (y':A) ==
                                           (k:num))
                                          ((num_mod:num->num->num->bool)
                                          (r:num))
                                          ==> (y':A) = (y:A))) [62]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),11,18,17,20,25,24,23,22,28,38,37,36,39;
                            (?!(y:A).
                                 (y:A) IN (s:A->bool) /\
                                 ~((y:A) = (x:A)) /\
                                 ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                  (k:num))
                                 ((num_mod:num->num->num->bool)
                                 (r:num)))
                            ==> (?(y:A).
                                     ((((y:A) IN (s:A->bool) /\
                                        ~((y:A) = (a:A))) /\
                                       ~((y:A) = (b:A))) /\
                                      ~((y:A) = (x:A)) /\
                                      ((f:A->num) (x:A) *
                                       (f:A->num) (y:A) ==
                                       (k:num))
                                      ((num_mod:num->num->num->bool)
                                      (r:num))) /\
                                     (!(y':A).
                                          (((y':A) IN (s:A->bool) /\
                                            ~((y':A) = (a:A))) /\
                                           ~((y':A) = (b:A))) /\
                                          ~((y':A) = (x:A)) /\
                                          ((f:A->num) (x:A) *
                                           (f:A->num) (y':A) ==
                                           (k:num))
                                          ((num_mod:num->num->num->bool)
                                          (r:num))
                                          ==> (y':A) = (y:A))) [63]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE]),11,18,17,20,25,24,23,22,28,38,37,36,62;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (C MATCH_MP (ASSUME (parse_term "(x:A) IN s"))))),11,18,17,20,25,24,23,22,28,38,37,36,63;
                          ((x:A) IN (s:A->bool) /\ ~((x:A) = (a:A))) /\
                          ~((x:A) = (b:A))
                          ==> (?(y:A).
                                   ((((y:A) IN (s:A->bool) /\
                                      ~((y:A) = (a:A))) /\
                                     ~((y:A) = (b:A))) /\
                                    ~((y:A) = (x:A)) /\
                                    ((f:A->num) (x:A) *
                                     (f:A->num) (y:A) ==
                                     (k:num))
                                    ((num_mod:num->num->num->bool)
                                    (r:num))) /\
                                   (!(y':A).
                                        (((y':A) IN (s:A->bool) /\
                                          ~((y':A) = (a:A))) /\
                                         ~((y':A) = (b:A))) /\
                                        ~((y':A) = (x:A)) /\
                                        ((f:A->num) (x:A) *
                                         (f:A->num) (y':A) ==
                                         (k:num))
                                        ((num_mod:num->num->num->bool)
                                        (r:num))
                                        ==> (y':A) = (y:A))) [64]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),11,18,17,20,25,24,23,22,28,35;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_DELETE]),11,18,17,20,25,24,23,22,28,64;
                        (s:A->bool) DELETE (a:A) DELETE (b:A) HAS_SIZE
                        2 * ((n:num) - 1) /\
                        (!(x:A).
                             (x:A) IN
                             (s:A->bool) DELETE (a:A) DELETE (b:A)
                             ==> (?(y:A).
                                      ((y:A) IN
                                       (s:A->bool) DELETE
                                       (a:A) DELETE
                                       (b:A) /\
                                       ~((y:A) = (x:A)) /\
                                       ((f:A->num) (x:A) *
                                        (f:A->num) (y:A) ==
                                        (k:num))
                                       ((num_mod:num->num->num->bool)
                                       (r:num))) /\
                                      (!(y':A).
                                           (y':A) IN
                                           (s:A->bool) DELETE
                                           (a:A) DELETE
                                           (b:A) /\
                                           ~((y':A) = (x:A)) /\
                                           ((f:A->num) (x:A) *
                                            (f:A->num) (y':A) ==
                                            (k:num))
                                           ((num_mod:num->num->num->bool)
                                           (r:num))
                                           ==> (y':A) = (y:A)))) [65]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),11,18,17,20,25,24,23,22,28,33,34;
                        ((nproduct:(A->bool)->(A->num)->num)
                         ((s:A->bool) DELETE (a:A) DELETE (b:A))
                         (f:A->num) ==
                         (k:num) EXP ((n:num) - 1))
                        ((num_mod:num->num->num->bool) (r:num))
                        ==> ((nproduct:(A->bool)->(A->num)->num)
                             (s:A->bool)
                             (f:A->num) ==
                             (k:num) EXP (n:num))
                            ((num_mod:num->num->num->bool) (r:num)) [66]
                        proof
                          assume ((nproduct:(A->bool)->(A->num)->num)
                                  ((s:A->bool) DELETE
                                   (a:A) DELETE
                                   (b:A))
                                  (f:A->num) ==
                                  (k:num) EXP ((n:num) - 1))
                                 ((num_mod:num->num->num->bool)
                                 (r:num)) [67];
                          (FINITE:(A->bool)->bool) (s:A->bool)
                          ==> (((f:A->num) (a:A) * (f:A->num) (b:A)) *
                               (nproduct:(A->bool)->(A->num)->num)
                               ((s:A->bool) DELETE (a:A) DELETE (b:A))
                               (f:A->num) ==
                               (k:num) * (k:num) EXP ((n:num) - 1))
                              ((num_mod:num->num->num->bool) (r:num)) [68]
                          proof
                            assume (FINITE:(A->bool)->bool) (s:A->bool) [69];
                            ((f:A->num) (a:A) * (f:A->num) (b:A) ==
                             (k:num))
                            ((num_mod:num->num->num->bool) (r:num)) /\
                            ((nproduct:(A->bool)->(A->num)->num)
                             ((s:A->bool) DELETE (a:A) DELETE (b:A))
                             (f:A->num) ==
                             (k:num) EXP ((n:num) - 1))
                            ((num_mod:num->num->num->bool) (r:num)) [70]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),11,17,20,25,24,23,22,28,67,69;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_MULT),11,17,20,25,24,23,22,28,67,69,70;
                          (FINITE:(A->bool)->bool) (s:A->bool)
                          ==> ((if (a:A) = (b:A)
                                then (f:A->num) (b:A) *
                                     (nproduct:(A->bool)->(A->num)->num)
                                     ((s:A->bool) DELETE
                                      (a:A) DELETE
                                      (b:A))
                                     (f:A->num)
                                else (f:A->num) (a:A) *
                                     (f:A->num) (b:A) *
                                     (nproduct:(A->bool)->(A->num)->num)
                                     ((s:A->bool) DELETE
                                      (a:A) DELETE
                                      (b:A))
                                     (f:A->num)) ==
                               (k:num) EXP (SUC:num->num) ((n:num) - 1))
                              ((num_mod:num->num->num->bool) (r:num)) [71]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_ASSOC; EXP]),11,17,20,25,24,23,22,28,67,68;
                          (FINITE:(A->bool)->bool) (s:A->bool)
                          ==> ((if (a:A) = (b:A)
                                then (f:A->num) (b:A) *
                                     (nproduct:(A->bool)->(A->num)->num)
                                     ((s:A->bool) DELETE
                                      (a:A) DELETE
                                      (b:A))
                                     (f:A->num)
                                else (f:A->num) (a:A) *
                                     (f:A->num) (b:A) *
                                     (nproduct:(A->bool)->(A->num)->num)
                                     ((s:A->bool) DELETE
                                      (a:A) DELETE
                                      (b:A))
                                     (f:A->num)) ==
                               (k:num) EXP (n:num))
                              ((num_mod:num->num->num->bool) (r:num)) [72]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) SUBST1_TAC
     (MATCH_MP (ARITH_RULE (parse_term "~(n = 0) ==> n = SUC(n - 1)"))))),11,17,20,25,24,23,22,28,67,71;
                          (FINITE:(A->bool)->bool) (s:A->bool)
                          ==> ((if (a:A) IN
                                   (b:A) INSERT
                                   ((s:A->bool) DELETE
                                    (a:A) DELETE
                                    (b:A))
                                then if (b:A) IN
                                        (s:A->bool) DELETE
                                        (a:A) DELETE
                                        (b:A)
                                     then (nproduct:(A->bool)->(A->num)->num)
                                          ((s:A->bool) DELETE
                                           (a:A) DELETE
                                           (b:A))
                                          (f:A->num)
                                     else (f:A->num) (b:A) *
                                          (nproduct:(A->bool)->(A->num)->num)
                                          ((s:A->bool) DELETE
                                           (a:A) DELETE
                                           (b:A))
                                          (f:A->num)
                                else (f:A->num) (a:A) *
                                     (if (b:A) IN
                                         (s:A->bool) DELETE
                                         (a:A) DELETE
                                         (b:A)
                                      then (nproduct:(A->bool)->(A->num)->num)
                                           ((s:A->bool) DELETE
                                            (a:A) DELETE
                                            (b:A))
                                           (f:A->num)
                                      else (f:A->num) (b:A) *
                                           (nproduct:(A->bool)->(A->num)->num)
                                           ((s:A->bool) DELETE
                                            (a:A) DELETE
                                            (b:A))
                                           (f:A->num))) ==
                               (k:num) EXP (n:num))
                              ((num_mod:num->num->num->bool) (r:num)) [73]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; IN_DELETE; MULT_CLAUSES]),11,17,20,25,24,23,22,28,67,72;
                          (FINITE:(A->bool)->bool) (s:A->bool)
                          ==> ((nproduct:(A->bool)->(A->num)->num)
                               ((a:A) INSERT
                                (b:A) INSERT
                                ((s:A->bool) DELETE (a:A) DELETE (b:A)))
                               (f:A->num) ==
                               (k:num) EXP (n:num))
                              ((num_mod:num->num->num->bool) (r:num)) [74]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_DELETE]),11,17,20,25,24,23,22,28,67,73;
                          ((nproduct:(A->bool)->(A->num)->num)
                           ((a:A) INSERT
                            (b:A) INSERT
                            ((s:A->bool) DELETE (a:A) DELETE (b:A)))
                           (f:A->num) ==
                           (k:num) EXP (n:num))
                          ((num_mod:num->num->num->bool) (r:num)) [75]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) ((o) MP_TAC CONJUNCT1) (REWRITE_RULE [HAS_SIZE]))),11,18,17,20,25,24,23,22,28,67,74;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "s"),11,18,17,20,25,24,23,22,28,67,75;
                        ((s:A->bool) DELETE (a:A) DELETE (b:A) HAS_SIZE
                         2 * ((n:num) - 1) /\
                         (!(x:A).
                              (x:A) IN
                              (s:A->bool) DELETE (a:A) DELETE (b:A)
                              ==> (?(y:A).
                                       ((y:A) IN
                                        (s:A->bool) DELETE
                                        (a:A) DELETE
                                        (b:A) /\
                                        ~((y:A) = (x:A)) /\
                                        ((f:A->num) (x:A) *
                                         (f:A->num) (y:A) ==
                                         (k:num))
                                        ((num_mod:num->num->num->bool)
                                        (r:num))) /\
                                       (!(y':A).
                                            (y':A) IN
                                            (s:A->bool) DELETE
                                            (a:A) DELETE
                                            (b:A) /\
                                            ~((y':A) = (x:A)) /\
                                            ((f:A->num) (x:A) *
                                             (f:A->num) (y':A) ==
                                             (k:num))
                                            ((num_mod:num->num->num->bool)
                                            (r:num))
                                            ==> (y':A) = (y:A))))
                         ==> ((nproduct:(A->bool)->(A->num)->num)
                              ((s:A->bool) DELETE (a:A) DELETE (b:A))
                              (f:A->num) ==
                              (k:num) EXP ((n:num) - 1))
                             ((num_mod:num->num->num->bool) (r:num)))
                        ==> ((nproduct:(A->bool)->(A->num)->num)
                             (s:A->bool)
                             (f:A->num) ==
                             (k:num) EXP (n:num))
                            ((num_mod:num->num->num->bool) (r:num)) [76]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),11,18,17,20,25,24,23,22,28,65,66;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),11,18,17,20,25,24,23,22,28,76;
                      ((s:A->bool) DELETE (a:A) DELETE (b:A) HAS_SIZE
                       2 * ((n:num) - 1) /\
                       (!(x:A).
                            (x:A) IN
                            (s:A->bool) DELETE (a:A) DELETE (b:A)
                            ==> (?(y:A).
                                     ((y:A) IN
                                      (s:A->bool) DELETE
                                      (a:A) DELETE
                                      (b:A) /\
                                      ~((y:A) = (x:A)) /\
                                      ((f:A->num) (x:A) *
                                       (f:A->num) (y:A) ==
                                       (k:num))
                                      ((num_mod:num->num->num->bool)
                                      (r:num))) /\
                                     (!(y':A).
                                          (y':A) IN
                                          (s:A->bool) DELETE
                                          (a:A) DELETE
                                          (b:A) /\
                                          ~((y':A) = (x:A)) /\
                                          ((f:A->num) (x:A) *
                                           (f:A->num) (y':A) ==
                                           (k:num))
                                          ((num_mod:num->num->num->bool)
                                          (r:num))
                                          ==> (y':A) = (y:A))))
                       ==> ((nproduct:(A->bool)->(A->num)->num)
                            ((s:A->bool) DELETE (a:A) DELETE (b:A))
                            (f:A->num) ==
                            (k:num) EXP ((n:num) - 1))
                           ((num_mod:num->num->num->bool) (r:num)))
                      ==> ((nproduct:(A->bool)->(A->num)->num)
                           (s:A->bool)
                           (f:A->num) ==
                           (k:num) EXP (n:num))
                          ((num_mod:num->num->num->bool) (r:num)) [77] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "s = (a:A) INSERT (b INSERT (s DELETE a DELETE b))")
  ((o) ASSUME_TAC SYM)),11,18,17,20,25,24,23,22,26,27;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL [parse_term "(s DELETE a) DELETE (b:A)"; parse_term "k:num"]))),11,18,17,20,25,24,23,22,77;
                    (?(y:A).
                         ((y:A) IN (s:A->bool) /\
                          ~((y:A) = (a:A)) /\
                          ((f:A->num) (a:A) * (f:A->num) (y:A) ==
                           (k:num))
                          ((num_mod:num->num->num->bool) (r:num))) /\
                         (!(y':A).
                              (y':A) IN (s:A->bool) /\
                              ~((y':A) = (a:A)) /\
                              ((f:A->num) (a:A) * (f:A->num) (y':A) ==
                               (k:num))
                              ((num_mod:num->num->num->bool) (r:num))
                              ==> (y':A) = (y:A)))
                    ==> (!(s:A->bool) (k:num).
                             (s:A->bool) HAS_SIZE 2 * ((n:num) - 1) /\
                             (!(x:A).
                                  (x:A) IN (s:A->bool)
                                  ==> (?(y:A).
                                           ((y:A) IN (s:A->bool) /\
                                            ~((y:A) = (x:A)) /\
                                            ((f:A->num) (x:A) *
                                             (f:A->num) (y:A) ==
                                             (k:num))
                                            ((num_mod:num->num->num->bool)
                                            (r:num))) /\
                                           (!(y':A).
                                                (y':A) IN (s:A->bool) /\
                                                ~
                                                ((y':A) = (x:A)) /\
                                                ((f:A->num) (x:A) *
                                                (f:A->num) (y':A) ==
                                                (k:num))
                                                (
                                                (num_mod:num->num->num->bool)
                                                (r:num))
                                                ==> 
                                                (y':A) = (y:A))))
                             ==> ((nproduct:(A->bool)->(A->num)->num)
                                  (s:A->bool)
                                  (f:A->num) ==
                                  (k:num) EXP ((n:num) - 1))
                                 ((num_mod:num->num->num->bool)
                                 (r:num)))
                    ==> ((nproduct:(A->bool)->(A->num)->num)
                         (s:A->bool)
                         (f:A->num) ==
                         (k:num) EXP (n:num))
                        ((num_mod:num->num->num->bool) (r:num)) [78]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:A") STRIP_ASSUME_TAC)),11,18,17,20,21;
                    (?!(y:A).
                         (y:A) IN (s:A->bool) /\
                         ~((y:A) = (a:A)) /\
                         ((f:A->num) (a:A) * (f:A->num) (y:A) ==
                          (k:num))
                         ((num_mod:num->num->num->bool) (r:num)))
                    ==> (!(s:A->bool) (k:num).
                             (s:A->bool) HAS_SIZE 2 * ((n:num) - 1) /\
                             (!(x:A).
                                  (x:A) IN (s:A->bool)
                                  ==> (?!(y:A).
                                           (y:A) IN (s:A->bool) /\
                                           ~((y:A) = (x:A)) /\
                                           ((f:A->num) (x:A) *
                                            (f:A->num) (y:A) ==
                                            (k:num))
                                           ((num_mod:num->num->num->bool)
                                           (r:num))))
                             ==> ((nproduct:(A->bool)->(A->num)->num)
                                  (s:A->bool)
                                  (f:A->num) ==
                                  (k:num) EXP ((n:num) - 1))
                                 ((num_mod:num->num->num->bool)
                                 (r:num)))
                    ==> ((nproduct:(A->bool)->(A->num)->num)
                         (s:A->bool)
                         (f:A->num) ==
                         (k:num) EXP (n:num))
                        ((num_mod:num->num->num->bool) (r:num)) [79]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE]),11,18,17,20,78;
                    ((a:A) IN (s:A->bool)
                     ==> (?!(y:A).
                              (y:A) IN (s:A->bool) /\
                              ~((y:A) = (a:A)) /\
                              ((f:A->num) (a:A) * (f:A->num) (y:A) ==
                               (k:num))
                              ((num_mod:num->num->num->bool) (r:num))))
                    ==> (!(s:A->bool) (k:num).
                             (s:A->bool) HAS_SIZE 2 * ((n:num) - 1) /\
                             (!(x:A).
                                  (x:A) IN (s:A->bool)
                                  ==> (?!(y:A).
                                           (y:A) IN (s:A->bool) /\
                                           ~((y:A) = (x:A)) /\
                                           ((f:A->num) (x:A) *
                                            (f:A->num) (y:A) ==
                                            (k:num))
                                           ((num_mod:num->num->num->bool)
                                           (r:num))))
                             ==> ((nproduct:(A->bool)->(A->num)->num)
                                  (s:A->bool)
                                  (f:A->num) ==
                                  (k:num) EXP ((n:num) - 1))
                                 ((num_mod:num->num->num->bool)
                                 (r:num)))
                    ==> ((nproduct:(A->bool)->(A->num)->num)
                         (s:A->bool)
                         (f:A->num) ==
                         (k:num) EXP (n:num))
                        ((num_mod:num->num->num->bool) (r:num)) [80]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ASSUME (parse_term "(a:A) IN s")]),11,18,17,20,79;
                    (!(s:A->bool) (k:num).
                         (s:A->bool) HAS_SIZE 2 * ((n:num) - 1) /\
                         (!(x:A).
                              (x:A) IN (s:A->bool)
                              ==> (?!(y:A).
                                       (y:A) IN (s:A->bool) /\
                                       ~((y:A) = (x:A)) /\
                                       ((f:A->num) (x:A) *
                                        (f:A->num) (y:A) ==
                                        (k:num))
                                       ((num_mod:num->num->num->bool)
                                       (r:num))))
                         ==> ((nproduct:(A->bool)->(A->num)->num)
                              (s:A->bool)
                              (f:A->num) ==
                              (k:num) EXP ((n:num) - 1))
                             ((num_mod:num->num->num->bool) (r:num)))
                    ==> ((nproduct:(A->bool)->(A->num)->num)
                         (s:A->bool)
                         (f:A->num) ==
                         (k:num) EXP (n:num))
                        ((num_mod:num->num->num->bool) (r:num)) [81]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "a:A")))),11,18,17,20,80;
                    ((n:num) - 1 < (n:num)
                     ==> (!(s:A->bool) (k:num).
                              (s:A->bool) HAS_SIZE 2 * ((n:num) - 1) /\
                              (!(x:A).
                                   (x:A) IN (s:A->bool)
                                   ==> (?!(y:A).
                                            (y:A) IN (s:A->bool) /\
                                            ~((y:A) = (x:A)) /\
                                            ((f:A->num) (x:A) *
                                             (f:A->num) (y:A) ==
                                             (k:num))
                                            ((num_mod:num->num->num->bool)
                                            (r:num))))
                              ==> ((nproduct:(A->bool)->(A->num)->num)
                                   (s:A->bool)
                                   (f:A->num) ==
                                   (k:num) EXP ((n:num) - 1))
                                  ((num_mod:num->num->num->bool)
                                  (r:num))))
                    ==> ((nproduct:(A->bool)->(A->num)->num)
                         (s:A->bool)
                         (f:A->num) ==
                         (k:num) EXP (n:num))
                        ((num_mod:num->num->num->bool) (r:num)) [82]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(n = 0) ==> n - 1 < n")]),11,18,17,20,81;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n - 1")))),5,11,18,17,20,82;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) (X_CHOOSE_TAC (parse_term "a:A"))
     (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]))),5,11,15,18,17,19;
                (s:A->bool) HAS_SIZE 2 * (n:num) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (?!(y:A).
                              (y:A) IN (s:A->bool) /\
                              ~((y:A) = (x:A)) /\
                              ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                               (k:num))
                              ((num_mod:num->num->num->bool) (r:num))))
                ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                     (f:A->num) ==
                     (k:num) EXP (n:num))
                    ((num_mod:num->num->num->bool) (r:num)) [83]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,11,15,16;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),5,11,15,83;
              (s:A->bool) HAS_SIZE 2 * (n:num) /\
              (!(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (?!(y:A).
                            (y:A) IN (s:A->bool) /\
                            ~((y:A) = (x:A)) /\
                            ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                             (k:num))
                            ((num_mod:num->num->num->bool) (r:num))))
              ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (f:A->num) ==
                   (k:num) EXP (n:num))
                  ((num_mod:num->num->num->bool) (r:num)) [84]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "s:A->bool = {}")),5,11,12,14;
            qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),5,11,84;
          qed
            by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),5,8,10;
        qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),5,7;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "s:A->bool")),5,6;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The two cases.                                                            *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_NONRESIDUE_FACT = Miz3_inline.prove
 (`!a p. prime p /\ ODD(p) /\
         coprime(a,p) /\ ~(a is_quadratic_residue (mod p))
         ==> (a EXP ((p - 1) DIV 2) == FACT(p - 1)) (mod p)`,
  ("@binding:100/reciprocity.ml:306:4:QUADRATIC_NONRESIDUE_FACT:0", {miz|!(a:num) (p:num).
    (prime:num->bool) (p:num) /\
    (ODD:num->bool) (p:num) /\
    (num_coprime:num#num->bool) ((a:num),(p:num)) /\
    ~((a:num) is_quadratic_residue
      (num_mod:num->num->num->bool) (p:num))
    ==> ((a:num) EXP (((p:num) - 1) DIV 2) ==
         (FACT:num->num) ((p:num) - 1))
        ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  !(a:num) (p:num).
      ~((a:num) is_quadratic_residue
        (num_mod:num->num->num->bool) (p:num))
      ==> (num_coprime:num#num->bool) ((a:num),(p:num))
      ==> (ODD:num->bool) (p:num)
      ==> (prime:num->bool) (p:num)
      ==> ((a:num) EXP (((p:num) - 1) DIV 2) ==
           (FACT:num->num) ((p:num) - 1))
          ((num_mod:num->num->num->bool) (p:num)) [2]
  proof
    let a p be num;
    assume ~((a:num) is_quadratic_residue
             (num_mod:num->num->num->bool) (p:num)) [3];
    assume (num_coprime:num#num->bool) ((a:num),(p:num)) [4];
    assume (ODD:num->bool) (p:num) [5];
    assume (prime:num->bool) (p:num) [6];
    !(m:num).
        1..(SUC:num->num) (2 * (m:num)) - 1 HAS_SIZE
        2 * ((SUC:num->num) (2 * (m:num)) - 1) DIV 2 [7]
    proof
      let m be num;
      1..2 * (m:num) HAS_SIZE 2 * (m:num) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [HAS_SIZE; FINITE_NUMSEG; CARD_NUMSEG; ADD_SUB]),6,4,3;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [SUC_SUB1; DIV_MULT; ARITH]),6,4,3,8;
    1..(p:num) - 1 HAS_SIZE 2 * ((p:num) - 1) DIV 2 [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) (CHOOSE_THEN SUBST1_TAC) (GEN_REWRITE_RULE I [ODD_EXISTS]))),6,5,4,3,7;
    (p:num) = 0
    ==> (!(x:num).
             (x:num) IN 1..(p:num) - 1
             ==> (?!(y:num).
                      (y:num) IN 1..(p:num) - 1 /\
                      ~((y:num) = (x:num)) /\
                      ((\(i:num). (i:num)) (x:num) *
                       (\(i:num). (i:num)) (y:num) ==
                       (a:num))
                      ((num_mod:num->num->num->bool) (p:num)))) [10]
    proof
      assume (p:num) = 0 [11];
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0])),6,5,4,3,11;
    ~((p:num) = 0)
    ==> (!(x:num).
             (x:num) IN 1..(p:num) - 1
             ==> (?!(y:num).
                      (y:num) IN 1..(p:num) - 1 /\
                      ~((y:num) = (x:num)) /\
                      ((\(i:num). (i:num)) (x:num) *
                       (\(i:num). (i:num)) (y:num) ==
                       (a:num))
                      ((num_mod:num->num->num->bool) (p:num)))) [12]
    proof
      assume ~((p:num) = 0) [13];
      !(x:num).
          (x:num) < (p:num)
          ==> 0 < (x:num)
          ==> (?!(y:num).
                   (0 < (y:num) /\ (y:num) < (p:num)) /\
                   ~((y:num) = (x:num)) /\
                   ((x:num) * (y:num) == (a:num))
                   ((num_mod:num->num->num->bool) (p:num))) [14]
      proof
        let x be num;
        assume (x:num) < (p:num) [15];
        assume 0 < (x:num) [16];
        !(x':num).
            (0 < (x':num) /\
             (x':num) < (p:num) /\
             ((x:num) * (x':num) == (a:num))
             ((num_mod:num->num->num->bool) (p:num))) =
            ((0 < (x':num) /\ (x':num) < (p:num)) /\
             ~((x':num) = (x:num)) /\
             ((x:num) * (x':num) == (a:num))
             ((num_mod:num->num->num->bool) (p:num))) [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [is_quadratic_residue; EXP_2]),6,5,4,3,13,16,15;
        (\(y:num).
             0 < (y:num) /\
             (y:num) < (p:num) /\
             ((x:num) * (y:num) == (a:num))
             ((num_mod:num->num->num->bool) (p:num))) =
        (\(y:num).
             (0 < (y:num) /\ (y:num) < (p:num)) /\
             ~((y:num) = (x:num)) /\
             ((x:num) * (y:num) == (a:num))
             ((num_mod:num->num->num->bool) (p:num))) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),6,5,4,3,13,16,15,17;
        (?!(y:num).
             0 < (y:num) /\
             (y:num) < (p:num) /\
             ((x:num) * (y:num) == (a:num))
             ((num_mod:num->num->num->bool) (p:num))) =
        (?!(y:num).
             (0 < (y:num) /\ (y:num) < (p:num)) /\
             ~((y:num) = (x:num)) /\
             ((x:num) * (y:num) == (a:num))
             ((num_mod:num->num->num->bool) (p:num))) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,3,13,16,15,18;
        (?!(y:num).
             0 < (y:num) /\
             (y:num) < (p:num) /\
             ((x:num) * (y:num) == (a:num))
             ((num_mod:num->num->num->bool) (p:num)))
        ==> (?!(y:num).
                 (0 < (y:num) /\ (y:num) < (p:num)) /\
                 ~((y:num) = (x:num)) /\
                 ((x:num) * (y:num) == (a:num))
                 ((num_mod:num->num->num->bool) (p:num))) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),6,5,4,3,13,16,15,19;
        ((prime:num->bool) (p:num) /\
         (num_coprime:num#num->bool) ((a:num),(p:num)) /\
         0 < (x:num) /\
         (x:num) < (p:num)
         ==> (?!(y:num).
                  0 < (y:num) /\
                  (y:num) < (p:num) /\
                  ((x:num) * (y:num) == (a:num))
                  ((num_mod:num->num->num->bool) (p:num))))
        ==> (?!(y:num).
                 (0 < (y:num) /\ (y:num) < (p:num)) /\
                 ~((y:num) = (x:num)) /\
                 ((x:num) * (y:num) == (a:num))
                 ((num_mod:num->num->num->bool) (p:num))) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,13,16,15,20;
        ((prime:num->bool) (p:num) /\
         (num_coprime:num#num->bool) ((p:num),(a:num)) /\
         0 < (x:num) /\
         (x:num) < (p:num)
         ==> (?!(y:num).
                  0 < (y:num) /\
                  (y:num) < (p:num) /\
                  ((x:num) * (y:num) == (a:num))
                  ((num_mod:num->num->num->bool) (p:num))))
        ==> (?!(y:num).
                 (0 < (y:num) /\ (y:num) < (p:num)) /\
                 ~((y:num) = (x:num)) /\
                 ((x:num) * (y:num) == (a:num))
                 ((num_mod:num->num->num->bool) (p:num))) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),6,5,4,3,13,16,15,21;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "a:num"; parse_term "p:num"; parse_term "x:num"]
     CONG_SOLVE_UNIQUE_NONTRIVIAL)),6,5,4,3,13,16,15,22;
      !(x:num).
          0 < (x:num) /\ (x:num) < (p:num)
          ==> (?!(y:num).
                   (0 < (y:num) /\ (y:num) < (p:num)) /\
                   ~((y:num) = (x:num)) /\
                   ((x:num) * (y:num) == (a:num))
                   ((num_mod:num->num->num->bool) (p:num))) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,3,13,14;
      !(x:num).
          (x:num) IN 1..(p:num) - 1
          ==> (?!(y:num).
                   (y:num) IN 1..(p:num) - 1 /\
                   ~((y:num) = (x:num)) /\
                   ((\(i:num). (i:num)) (x:num) *
                    (\(i:num). (i:num)) (y:num) ==
                    (a:num))
                   ((num_mod:num->num->num->bool) (p:num))) [24]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [IN_NUMSEG;
  ARITH_RULE (parse_term "1 <= x <=> 0 < x");
  ARITH_RULE (parse_term "~(p = 0) ==> (x <= p - 1 <=> x < p)")])),6,5,4,3,13,23;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC)),6,5,4,3,13,24;
    !(x:num).
        (x:num) IN 1..(p:num) - 1
        ==> (?!(y:num).
                 (y:num) IN 1..(p:num) - 1 /\
                 ~((y:num) = (x:num)) /\
                 ((\(i:num). (i:num)) (x:num) *
                  (\(i:num). (i:num)) (y:num) ==
                  (a:num))
                 ((num_mod:num->num->num->bool) (p:num))) [25]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 0"))),6,5,4,3,10,12;
    1..(p:num) - 1 HAS_SIZE 2 * ((p:num) - 1) DIV 2 /\
    (!(x:num).
         (x:num) IN 1..(p:num) - 1
         ==> (?!(y:num).
                  (y:num) IN 1..(p:num) - 1 /\
                  ~((y:num) = (x:num)) /\
                  ((\(i:num). (i:num)) (x:num) *
                   (\(i:num). (i:num)) (y:num) ==
                   (a:num))
                  ((num_mod:num->num->num->bool) (p:num)))) [26]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC)),6,5,4,3,9,25;
    ((nproduct:(num->bool)->(num->num)->num) (1..(p:num) - 1)
     (\(i:num). (i:num)) ==
     (a:num) EXP (((p:num) - 1) DIV 2))
    ((num_mod:num->num->num->bool) (p:num)) [27]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC NPRODUCT_PAIRUP_INDUCT),6,5,4,3,26;
    ((a:num) EXP (((p:num) - 1) DIV 2) ==
     (nproduct:(num->bool)->(num->num)->num) (1..(p:num) - 1)
     (\(i:num). (i:num)))
    ((num_mod:num->num->num->bool) (p:num)) [28]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [CONG_SYM]),6,5,4,3,27;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FACT_NPRODUCT]),6,5,4,3,28;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let QUADRATIC_RESIDUE_FACT = Miz3_inline.prove
 (`!a p. prime p /\ ODD(p) /\
         coprime(a,p) /\ a is_quadratic_residue (mod p)
         ==> (a EXP ((p - 1) DIV 2) == FACT(p - 2)) (mod p)`,
  ("@binding:100/reciprocity.ml:327:4:QUADRATIC_RESIDUE_FACT:0", {miz|!(a:num) (p:num).
    (prime:num->bool) (p:num) /\
    (ODD:num->bool) (p:num) /\
    (num_coprime:num#num->bool) ((a:num),(p:num)) /\
    (a:num) is_quadratic_residue (num_mod:num->num->num->bool) (p:num)
    ==> ((a:num) EXP (((p:num) - 1) DIV 2) ==
         (FACT:num->num) ((p:num) - 2))
        ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  !(a:num) (p:num).
      (a:num) is_quadratic_residue
      (num_mod:num->num->num->bool) (p:num)
      ==> (num_coprime:num#num->bool) ((a:num),(p:num))
      ==> (ODD:num->bool) (p:num)
      ==> (prime:num->bool) (p:num)
      ==> ((a:num) EXP (((p:num) - 1) DIV 2) ==
           (FACT:num->num) ((p:num) - 2))
          ((num_mod:num->num->num->bool) (p:num)) [2]
  proof
    let a p be num;
    assume (a:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (p:num) [3];
    assume (num_coprime:num#num->bool) ((a:num),(p:num)) [4];
    assume (ODD:num->bool) (p:num) [5];
    assume (prime:num->bool) (p:num) [6];
    (p:num) = 2
    ==> (ODD:num->bool) (p:num)
    ==> 2 <= (p:num)
    ==> 3 <= (p:num) /\ ~((p:num) = 0) [7]
    proof
      assume (p:num) = 2 [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH]),6,4,3,8;
    ~((p:num) = 2)
    ==> (ODD:num->bool) (p:num)
    ==> 2 <= (p:num)
    ==> 3 <= (p:num) /\ ~((p:num) = 0) [9]
    proof
      assume ~((p:num) = 2) [10];
      ~((p:num) = 2)
      ==> (ODD:num->bool) (p:num)
      ==> 2 <= (p:num)
      ==> 3 <= (p:num) /\ ~((p:num) = 0) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),6,4,3;
      (ODD:num->bool) (p:num)
      ==> 2 <= (p:num)
      ==> 3 <= (p:num) /\ ~((p:num) = 0) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(p = 2)")),6,4,3,10,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH]),6,4,3,10,12;
    (ODD:num->bool) (p:num)
    ==> 2 <= (p:num)
    ==> 3 <= (p:num) /\ ~((p:num) = 0) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 2")),6,4,3,7,9;
    2 <= (p:num) ==> 3 <= (p:num) /\ ~((p:num) = 0) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "ODD(p)")),6,5,4,3,13;
    3 <= (p:num) /\ ~((p:num) = 0) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP PRIME_GE_2))),6,5,4,3,14;
    ~((p:num) = 0)
    ==> 3 <= (p:num)
    ==> ((FACT:num->num) ((p:num) - 2) ==
         (a:num) EXP (((p:num) - 1) DIV 2))
        ((num_mod:num->num->num->bool) (p:num)) [16]
    proof
      assume ~((p:num) = 0) [17];
      assume 3 <= (p:num) [18];
      !(x:num) (y:num).
          0 < (x:num) /\
          (x:num) < (p:num) /\
          0 < (y:num) /\
          (y:num) < (p:num) /\
          (x:num) + (y:num) = (p:num) /\
          ((x:num) * (x:num) == (a:num))
          ((num_mod:num->num->num->bool) (p:num)) /\
          ((y:num) * (y:num) == (a:num))
          ((num_mod:num->num->num->bool) (p:num)) /\
          (!(z:num).
               0 < (z:num) /\
               (z:num) < (p:num) /\
               ((z:num) * (z:num) == (a:num))
               ((num_mod:num->num->num->bool) (p:num))
               ==> (z:num) = (x:num) \/ (z:num) = (y:num))
          ==> ((FACT:num->num) ((p:num) - 2) ==
               (a:num) EXP (((p:num) - 1) DIV 2))
              ((num_mod:num->num->num->bool) (p:num)) [19]
      proof
        let x y be num;
        (!(z:num).
             0 < (z:num) /\
             (z:num) < (p:num) /\
             ((z:num) * (z:num) == (a:num))
             ((num_mod:num->num->num->bool) (p:num))
             ==> (z:num) = (x:num) \/ (z:num) = (y:num))
        ==> ((y:num) * (y:num) == (a:num))
            ((num_mod:num->num->num->bool) (p:num))
        ==> ((x:num) * (x:num) == (a:num))
            ((num_mod:num->num->num->bool) (p:num))
        ==> (x:num) + (y:num) = (p:num)
        ==> (y:num) < (p:num)
        ==> 0 < (y:num)
        ==> (x:num) < (p:num)
        ==> 0 < (x:num)
        ==> ((FACT:num->num) ((p:num) - 2) ==
             (a:num) EXP (((p:num) - 1) DIV 2))
            ((num_mod:num->num->num->bool) (p:num)) [20]
        proof
          assume !(z:num).
                     0 < (z:num) /\
                     (z:num) < (p:num) /\
                     ((z:num) * (z:num) == (a:num))
                     ((num_mod:num->num->num->bool) (p:num))
                     ==> (z:num) = (x:num) \/ (z:num) = (y:num) [21];
          assume ((y:num) * (y:num) == (a:num))
                 ((num_mod:num->num->num->bool) (p:num)) [22];
          assume ((x:num) * (x:num) == (a:num))
                 ((num_mod:num->num->num->bool) (p:num)) [23];
          assume (x:num) + (y:num) = (p:num) [24];
          assume (y:num) < (p:num) [25];
          assume 0 < (y:num) [26];
          assume (x:num) < (p:num) [27];
          assume 0 < (x:num) [28];
          ~((x:num) = (y:num)) [29]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ODD_ADD]),6,5,4,18,17,28,27,26,25,24,23,22,21;
          ~((x:num) = (y:num))
          ==> ((FACT:num->num) ((p:num) - 2) ==
               (a:num) EXP (((p:num) - 1) DIV 2))
              ((num_mod:num->num->num->bool) (p:num)) [30]
          proof
            assume ~((x:num) = (y:num)) [31];
            !(u:num).
                ((0 < (u:num) /\ (u:num) < (p:num)) /\
                 ~((u:num) = (x:num))) /\
                ~((u:num) = (y:num))
                ==> (?!(y':num).
                         (((0 < (y':num) /\ (y':num) < (p:num)) /\
                           ~((y':num) = (x:num))) /\
                          ~((y':num) = (y:num))) /\
                         ~((y':num) = (u:num)) /\
                         ((u:num) * (y':num) == (a:num))
                         ((num_mod:num->num->num->bool) (p:num))) [32]
            proof
              let u be num;
              ~((u:num) = (y:num))
              ==> ~((u:num) = (x:num))
              ==> (u:num) < (p:num)
              ==> 0 < (u:num)
              ==> (?!(y':num).
                       (((0 < (y':num) /\ (y':num) < (p:num)) /\
                         ~((y':num) = (x:num))) /\
                        ~((y':num) = (y:num))) /\
                       ~((y':num) = (u:num)) /\
                       ((u:num) * (y':num) == (a:num))
                       ((num_mod:num->num->num->bool) (p:num))) [33]
              proof
                assume ~((u:num) = (y:num)) [34];
                assume ~((u:num) = (x:num)) [35];
                assume (u:num) < (p:num) [36];
                assume 0 < (u:num) [37];
                !(y':num).
                    (0 < (y':num) /\
                     (y':num) < (p:num) /\
                     ((u:num) * (y':num) == (a:num))
                     ((num_mod:num->num->num->bool) (p:num))) =
                    ((((0 < (y':num) /\ (y':num) < (p:num)) /\
                       ~((y':num) = (x:num))) /\
                      ~((y':num) = (y:num))) /\
                     ~((y':num) = (u:num)) /\
                     ((u:num) * (y':num) == (a:num))
                     ((num_mod:num->num->num->bool) (p:num))) [38]
                proof
                  let y' be num;
                  ((u:num) * (y':num) == (a:num))
                  ((num_mod:num->num->num->bool) (p:num))
                  ==> (y':num) < (p:num)
                  ==> 0 < (y':num)
                  ==> (((0 < (y':num) /\ (y':num) < (p:num)) /\
                        ~((y':num) = (x:num))) /\
                       ~((y':num) = (y:num))) /\
                      ~((y':num) = (u:num)) /\
                      ((u:num) * (y':num) == (a:num))
                      ((num_mod:num->num->num->bool) (p:num)) [39]
                  proof
                    assume ((u:num) * (y':num) == (a:num))
                           ((num_mod:num->num->num->bool) (p:num)) [40];
                    assume (y':num) < (p:num) [41];
                    assume 0 < (y':num) [42];
                    ((u:num) * (x:num) == (a:num))
                    ((num_mod:num->num->num->bool) (p:num))
                    ==> (F:bool) [43]
                    proof
                      assume ((u:num) * (x:num) == (a:num))
                             ((num_mod:num->num->num->bool) (p:num)) [44];
                      ((x:num) * (u:num) == (a:num))
                      ((num_mod:num->num->num->bool) (p:num))
                      ==> (F:bool) [45]
                      proof
                        assume ((x:num) * (u:num) == (a:num))
                               ((num_mod:num->num->num->bool) (p:num)) [46];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CONG_SOLVE_UNIQUE; PRIME_0; PRIME_COPRIME_LT]),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,28,27,46;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (ONCE_REWRITE_RULE [MULT_SYM])),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,28,27,44,45;
                    ~((y':num) = (x:num)) [47]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,42,41,40,43;
                    ((u:num) * (y:num) == (a:num))
                    ((num_mod:num->num->num->bool) (p:num))
                    ==> (F:bool) [48]
                    proof
                      assume ((u:num) * (y:num) == (a:num))
                             ((num_mod:num->num->num->bool) (p:num)) [49];
                      ((y:num) * (u:num) == (a:num))
                      ((num_mod:num->num->num->bool) (p:num))
                      ==> (F:bool) [50]
                      proof
                        assume ((y:num) * (u:num) == (a:num))
                               ((num_mod:num->num->num->bool) (p:num)) [51];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CONG_SOLVE_UNIQUE; PRIME_0; PRIME_COPRIME_LT]),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,26,25,51;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (ONCE_REWRITE_RULE [MULT_SYM])),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,26,25,49,50;
                    ~((y':num) = (y:num)) [52]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,42,41,40,48;
                    ((u:num) * (u:num) == (a:num))
                    ((num_mod:num->num->num->bool) (p:num))
                    ==> (F:bool) [53]
                    proof
                      assume ((u:num) * (u:num) == (a:num))
                             ((num_mod:num->num->num->bool) (p:num)) [54];
                      (F:bool) [55]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CONG_SOLVE_UNIQUE; PRIME_0; PRIME_COPRIME_LT]),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,37,36,54;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (ONCE_REWRITE_RULE [MULT_SYM])),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,37,36,54,55;
                    ~((y':num) = (u:num)) [56]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,42,41,40,53;
                    (~((y':num) = (x:num)) /\ ~((y':num) = (y:num))) /\
                    ~((y':num) = (u:num)) [57]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,42,41,40,47,52,56;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,42,41,40,57;
                  0 < (y':num) /\
                  (y':num) < (p:num) /\
                  ((u:num) * (y':num) == (a:num))
                  ((num_mod:num->num->num->bool) (p:num))
                  ==> (((0 < (y':num) /\ (y':num) < (p:num)) /\
                        ~((y':num) = (x:num))) /\
                       ~((y':num) = (y:num))) /\
                      ~((y':num) = (u:num)) /\
                      ((u:num) * (y':num) == (a:num))
                      ((num_mod:num->num->num->bool) (p:num)) [58]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,39;
                  ((u:num) * (y':num) == (a:num))
                  ((num_mod:num->num->num->bool) (p:num))
                  ==> ~((y':num) = (u:num))
                  ==> ~((y':num) = (y:num))
                  ==> ~((y':num) = (x:num))
                  ==> (y':num) < (p:num)
                  ==> 0 < (y':num)
                  ==> 0 < (y':num) /\
                      (y':num) < (p:num) /\
                      ((u:num) * (y':num) == (a:num))
                      ((num_mod:num->num->num->bool) (p:num)) [59]
                  proof
                    assume ((u:num) * (y':num) == (a:num))
                           ((num_mod:num->num->num->bool) (p:num)) [60];
                    assume ~((y':num) = (u:num)) [61];
                    assume ~((y':num) = (y:num)) [62];
                    assume ~((y':num) = (x:num)) [63];
                    assume (y':num) < (p:num) [64];
                    assume 0 < (y':num) [65];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,65,64,63,62,61,60;
                  (((0 < (y':num) /\ (y':num) < (p:num)) /\
                    ~((y':num) = (x:num))) /\
                   ~((y':num) = (y:num))) /\
                  ~((y':num) = (u:num)) /\
                  ((u:num) * (y':num) == (a:num))
                  ((num_mod:num->num->num->bool) (p:num))
                  ==> 0 < (y':num) /\
                      (y':num) < (p:num) /\
                      ((u:num) * (y':num) == (a:num))
                      ((num_mod:num->num->num->bool) (p:num)) [66]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,59;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (EQ_TAC),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,58,66;
                (\(y:num).
                     0 < (y:num) /\
                     (y:num) < (p:num) /\
                     ((u:num) * (y:num) == (a:num))
                     ((num_mod:num->num->num->bool) (p:num))) =
                (\(y':num).
                     (((0 < (y':num) /\ (y':num) < (p:num)) /\
                       ~((y':num) = (x:num))) /\
                      ~((y':num) = (y:num))) /\
                     ~((y':num) = (u:num)) /\
                     ((u:num) * (y':num) == (a:num))
                     ((num_mod:num->num->num->bool) (p:num))) [67]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABS_TAC),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,38;
                (?!(y:num).
                     0 < (y:num) /\
                     (y:num) < (p:num) /\
                     ((u:num) * (y:num) == (a:num))
                     ((num_mod:num->num->num->bool) (p:num))) =
                (?!(y':num).
                     (((0 < (y':num) /\ (y':num) < (p:num)) /\
                       ~((y':num) = (x:num))) /\
                      ~((y':num) = (y:num))) /\
                     ~((y':num) = (u:num)) /\
                     ((u:num) * (y':num) == (a:num))
                     ((num_mod:num->num->num->bool) (p:num))) [68]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,67;
                (?!(y:num).
                     0 < (y:num) /\
                     (y:num) < (p:num) /\
                     ((u:num) * (y:num) == (a:num))
                     ((num_mod:num->num->num->bool) (p:num)))
                ==> (?!(y':num).
                         (((0 < (y':num) /\ (y':num) < (p:num)) /\
                           ~((y':num) = (x:num))) /\
                          ~((y':num) = (y:num))) /\
                         ~((y':num) = (u:num)) /\
                         ((u:num) * (y':num) == (a:num))
                         ((num_mod:num->num->num->bool) (p:num))) [69]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,68;
                ((prime:num->bool) (p:num) /\
                 (num_coprime:num#num->bool) ((a:num),(p:num)) /\
                 0 < (u:num) /\
                 (u:num) < (p:num)
                 ==> (?!(y:num).
                          0 < (y:num) /\
                          (y:num) < (p:num) /\
                          ((u:num) * (y:num) == (a:num))
                          ((num_mod:num->num->num->bool) (p:num))))
                ==> (?!(y':num).
                         (((0 < (y':num) /\ (y':num) < (p:num)) /\
                           ~((y':num) = (x:num))) /\
                          ~((y':num) = (y:num))) /\
                         ~((y':num) = (u:num)) /\
                         ((u:num) * (y':num) == (a:num))
                         ((num_mod:num->num->num->bool) (p:num))) [70]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,69;
                ((prime:num->bool) (p:num) /\
                 (num_coprime:num#num->bool) ((p:num),(a:num)) /\
                 0 < (u:num) /\
                 (u:num) < (p:num)
                 ==> (?!(y:num).
                          0 < (y:num) /\
                          (y:num) < (p:num) /\
                          ((u:num) * (y:num) == (a:num))
                          ((num_mod:num->num->num->bool) (p:num))))
                ==> (?!(y':num).
                         (((0 < (y':num) /\ (y':num) < (p:num)) /\
                           ~((y':num) = (x:num))) /\
                          ~((y':num) = (y:num))) /\
                         ~((y':num) = (u:num)) /\
                         ((u:num) * (y':num) == (a:num))
                         ((num_mod:num->num->num->bool) (p:num))) [71]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,70;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "a:num"; parse_term "p:num"; parse_term "u:num"]
     CONG_SOLVE_UNIQUE_NONTRIVIAL)),6,5,4,18,17,28,27,26,25,24,23,22,21,31,37,36,35,34,71;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,18,17,28,27,26,25,24,23,22,21,31,33;
            !(x':num).
                ((0 < (x':num) /\ (x':num) < (p:num)) /\
                 ~((x':num) = (x:num))) /\
                ~((x':num) = (y:num))
                ==> (?!(y':num).
                         (((0 < (y':num) /\ (y':num) < (p:num)) /\
                           ~((y':num) = (x:num))) /\
                          ~((y':num) = (y:num))) /\
                         ~((y':num) = (x':num)) /\
                         ((x':num) * (y':num) == (a:num))
                         ((num_mod:num->num->num->bool) (p:num))) [72]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:num")),6,5,4,18,17,28,27,26,25,24,23,22,21,31,32;
            (p:num) - 3 = 2 * ((p:num) - 3) DIV 2 /\
            (!(x':num).
                 ((0 < (x':num) /\ (x':num) < (p:num)) /\
                  ~((x':num) = (x:num))) /\
                 ~((x':num) = (y:num))
                 ==> (?!(y':num).
                          (((0 < (y':num) /\ (y':num) < (p:num)) /\
                            ~((y':num) = (x:num))) /\
                           ~((y':num) = (y:num))) /\
                          ~((y':num) = (x':num)) /\
                          ((x':num) * (y':num) == (a:num))
                          ((num_mod:num->num->num->bool) (p:num)))) [73]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM EVEN_DIV; EVEN_SUB; ARITH; NOT_EVEN]),6,5,4,18,17,28,27,26,25,24,23,22,21,31,72;
            (p:num) - 1 - 1 - 1 = 2 * ((p:num) - 3) DIV 2 /\
            (!(x':num).
                 ((0 < (x':num) /\ (x':num) < (p:num)) /\
                  ~((x':num) = (x:num))) /\
                 ~((x':num) = (y:num))
                 ==> (?!(y':num).
                          (((0 < (y':num) /\ (y':num) < (p:num)) /\
                            ~((y':num) = (x:num))) /\
                           ~((y':num) = (y:num))) /\
                          ~((y':num) = (x':num)) /\
                          ((x':num) * (y':num) == (a:num))
                          ((num_mod:num->num->num->bool) (p:num)))) [74]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [ARITH_RULE (parse_term "p - 1 - 1 - 1 = p - 3")]),6,5,4,18,17,28,27,26,25,24,23,22,21,31,73;
            (1..(p:num) - 1) DELETE (x:num) DELETE (y:num) HAS_SIZE
            2 * ((p:num) - 3) DIV 2 /\
            (!(x':num).
                 (x':num) IN
                 (1..(p:num) - 1) DELETE (x:num) DELETE (y:num)
                 ==> (?!(y':num).
                          (y':num) IN
                          (1..(p:num) - 1) DELETE
                          (x:num) DELETE
                          (y:num) /\
                          ~((y':num) = (x':num)) /\
                          ((\(i:num). (i:num)) (x':num) *
                           (\(i:num). (i:num)) (y':num) ==
                           (a:num))
                          ((num_mod:num->num->num->bool) (p:num)))) [75] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [HAS_SIZE;
  FINITE_DELETE;
  FINITE_NUMSEG;
  IN_NUMSEG_1;
  CARD_DELETE;
  IN_DELETE;
  CARD_NUMSEG_1])),6,5,4,18,17,28,27,26,25,24,23,22,21,31,74;
            (((p:num) - 1) * (FACT:num->num) ((p:num) - 2) ==
             ((p:num) - 1) * (a:num) EXP (((p:num) - 1) DIV 2))
            ((num_mod:num->num->num->bool) (p:num))
            ==> ((FACT:num->num) ((p:num) - 2) ==
                 (a:num) EXP (((p:num) - 1) DIV 2))
                ((num_mod:num->num->num->bool) (p:num)) [76]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [COPRIME_MINUS1; CONG_MULT_LCANCEL; CONG_SYM]),6,5,4,18,17,28,27,26,25,24,23,22,21,31;
            ((SUC:num->num) ((p:num) - 2) *
             (FACT:num->num) ((p:num) - 2) ==
             (SUC:num->num) ((p:num) - 2) *
             (a:num) EXP ((SUC:num->num) ((p:num) - 2) DIV 2))
            ((num_mod:num->num->num->bool) (p:num))
            ==> ((FACT:num->num) ((p:num) - 2) ==
                 (a:num) EXP ((SUC:num->num) ((p:num) - 2) DIV 2))
                ((num_mod:num->num->num->bool) (p:num)) [77]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "3 <= p ==> SUC(p - 2) = p - 1")]),6,5,4,18,17,28,27,26,25,24,23,22,21,31,76;
            ((FACT:num->num) ((p:num) - 1) ==
             ((p:num) - 1) * (a:num) EXP (((p:num) - 1) DIV 2))
            ((num_mod:num->num->num->bool) (p:num))
            ==> ((FACT:num->num) ((p:num) - 2) ==
                 (a:num) EXP (((p:num) - 1) DIV 2))
                ((num_mod:num->num->num->bool) (p:num)) [78]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FACT; ARITH_RULE (parse_term "3 <= p ==> p - 1 = SUC(p - 2)")]),6,5,4,18,17,28,27,26,25,24,23,22,21,31,77;
            ((nproduct:(num->bool)->(num->num)->num) (1..(p:num) - 1)
             (\(i:num). (i:num)) ==
             ((p:num) - 1) *
             (a:num) *
             (a:num) EXP (((p:num) - 3) DIV 2))
            ((num_mod:num->num->num->bool) (p:num))
            ==> ((FACT:num->num) ((p:num) - 2) ==
                 (a:num) EXP (((p:num) - 1) DIV 2))
                ((num_mod:num->num->num->bool) (p:num)) [79]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM (CONJUNCT2 EXP);
  GSYM FACT_NPRODUCT;
  ARITH_RULE (parse_term "3 <= p ==> SUC((p - 3) DIV 2) = (p - 1) DIV 2")]),6,5,4,18,17,28,27,26,25,24,23,22,21,31,78;
            (((x:num) * (y:num)) *
             (nproduct:(num->bool)->(num->num)->num)
             ((1..(p:num) - 1) DELETE (x:num) DELETE (y:num))
             (\(i:num). (i:num)) ==
             (((p:num) - 1) * (a:num)) *
             (a:num) EXP (((p:num) - 3) DIV 2))
            ((num_mod:num->num->num->bool) (p:num))
            ==> ((FACT:num->num) ((p:num) - 2) ==
                 (a:num) EXP (((p:num) - 1) DIV 2))
                ((num_mod:num->num->num->bool) (p:num)) [80] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [NPRODUCT_DELETE;
  GSYM MULT_ASSOC;
  IN_DELETE;
  FINITE_DELETE;
  IN_NUMSEG_1;
  FINITE_NUMSEG]),6,5,4,18,17,28,27,26,25,24,23,22,21,31,79;
            ((x:num) * (y:num) == ((p:num) - 1) * (a:num))
            ((num_mod:num->num->num->bool) (p:num)) /\
            ((nproduct:(num->bool)->(num->num)->num)
             ((1..(p:num) - 1) DELETE (x:num) DELETE (y:num))
             (\(i:num). (i:num)) ==
             (a:num) EXP (((p:num) - 3) DIV 2))
            ((num_mod:num->num->num->bool) (p:num))
            ==> ((FACT:num->num) ((p:num) - 2) ==
                 (a:num) EXP (((p:num) - 1) DIV 2))
                ((num_mod:num->num->num->bool) (p:num)) [81]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CONG_MULT))),6,5,4,18,17,28,27,26,25,24,23,22,21,31,80;
            (0 < (x:num) /\
             (x:num) < (p:num) /\
             ((x:num) EXP 2 == (a:num))
             ((num_mod:num->num->num->bool) (p:num))
             ==> ((x:num) * ((p:num) - (x:num)) ==
                  ((p:num) - 1) * (a:num))
                 ((num_mod:num->num->num->bool) (p:num)))
            ==> ((nproduct:(num->bool)->(num->num)->num)
                 ((1..(p:num) - 1) DELETE (x:num) DELETE (y:num))
                 (\(i:num). (i:num)) ==
                 (a:num) EXP (((p:num) - 3) DIV 2))
                ((num_mod:num->num->num->bool) (p:num))
            ==> ((FACT:num->num) ((p:num) - 2) ==
                 (a:num) EXP (((p:num) - 1) DIV 2))
                ((num_mod:num->num->num->bool) (p:num)) [82]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [EXP_2; IMP_IMP; ARITH_RULE (parse_term "x + y = p ==> p - x = y")]),6,5,4,18,17,28,27,26,25,24,23,22,21,31,81;
            ((nproduct:(num->bool)->(num->num)->num)
             ((1..(p:num) - 1) DELETE (x:num) DELETE (y:num))
             (\(i:num). (i:num)) ==
             (a:num) EXP (((p:num) - 3) DIV 2))
            ((num_mod:num->num->num->bool) (p:num))
            ==> ((FACT:num->num) ((p:num) - 2) ==
                 (a:num) EXP (((p:num) - 1) DIV 2))
                ((num_mod:num->num->num->bool) (p:num)) [83]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "p:num"; parse_term "x:num"]
     QUADRATIC_RESIDUE_PAIR_PRODUCT)),6,5,4,18,17,28,27,26,25,24,23,22,21,31,82;
            ((1..(p:num) - 1) DELETE (x:num) DELETE (y:num) HAS_SIZE
             2 * ((p:num) - 3) DIV 2 /\
             (!(x':num).
                  (x':num) IN
                  (1..(p:num) - 1) DELETE (x:num) DELETE (y:num)
                  ==> (?!(y':num).
                           (y':num) IN
                           (1..(p:num) - 1) DELETE
                           (x:num) DELETE
                           (y:num) /\
                           ~((y':num) = (x':num)) /\
                           ((\(i:num). (i:num)) (x':num) *
                            (\(i:num). (i:num)) (y':num) ==
                            (a:num))
                           ((num_mod:num->num->num->bool) (p:num))))
             ==> ((nproduct:(num->bool)->(num->num)->num)
                  ((1..(p:num) - 1) DELETE (x:num) DELETE (y:num))
                  (\(i:num). (i:num)) ==
                  (a:num) EXP (((p:num) - 3) DIV 2))
                 ((num_mod:num->num->num->bool) (p:num)))
            ==> ((FACT:num->num) ((p:num) - 2) ==
                 (a:num) EXP (((p:num) - 1) DIV 2))
                ((num_mod:num->num->num->bool) (p:num)) [84]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC)),6,5,4,18,17,28,27,26,25,24,23,22,21,31,75,83;
            ((FACT:num->num) ((p:num) - 2) ==
             (a:num) EXP (((p:num) - 1) DIV 2))
            ((num_mod:num->num->num->bool) (p:num)) [85]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\i:num. i";
     parse_term "p:num";
     parse_term "(p - 3) DIV 2";
     parse_term "(1..p-1) DELETE x DELETE y";
     parse_term "a:num"] NPRODUCT_PAIRUP_INDUCT)),6,5,4,18,17,28,27,26,25,24,23,22,21,31,84;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,18,17,28,27,26,25,24,23,22,21,31,85;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(x:num = y)") ASSUME_TAC),6,5,4,18,17,28,27,26,25,24,23,22,21,29,30;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,18,17,20;
      (a:num) is_quadratic_residue
      (num_mod:num->num->num->bool) (p:num)
      ==> ((FACT:num->num) ((p:num) - 2) ==
           (a:num) EXP (((p:num) - 1) DIV 2))
          ((num_mod:num->num->num->bool) (p:num)) [86]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [EXP_2; IS_QUADRATIC_RESIDUE_PAIR; LEFT_IMP_EXISTS_THM]),6,5,4,18,17,19;
      ((FACT:num->num) ((p:num) - 2) ==
       (a:num) EXP (((p:num) - 1) DIV 2))
      ((num_mod:num->num->num->bool) (p:num)) [87]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "a is_quadratic_residue (mod p)")),6,5,4,3,18,17,86;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,3,18,17,87;
    ((FACT:num->num) ((p:num) - 2) ==
     (a:num) EXP (((p:num) - 1) DIV 2))
    ((num_mod:num->num->num->bool) (p:num)) [88]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "3 <= p /\\ ~(p = 0)") STRIP_ASSUME_TAC),6,5,4,3,15,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [CONG_SYM]),6,5,4,3,88;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* We immediately get one part of Wilson's theorem.                          *)
(* ------------------------------------------------------------------------- *)

let WILSON_LEMMA = Miz3_inline.prove
 (`!p. prime(p) ==> (FACT(p - 2) == 1) (mod p)`,
  ("@binding:100/reciprocity.ml:373:4:WILSON_LEMMA:0", {miz|!(p:num).
    (prime:num->bool) (p:num)
    ==> ((FACT:num->num) ((p:num) - 2) == 1)
        ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  let p be num;
  assume (prime:num->bool) (p:num) [2];
  (prime:num->bool) 2
  ==> (1 == (FACT:num->num) (2 - 2)) ((num_mod:num->num->num->bool) 2) [3]
  proof
    assume (prime:num->bool) 2 [4];
    (1 == 1) ((num_mod:num->num->num->bool) 2) [5]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC CONG_CONV),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),4,5;
  (ODD:num->bool) (p:num)
  ==> (1 == (FACT:num->num) ((p:num) - 2))
      ((num_mod:num->num->num->bool) (p:num)) [6]
  proof
    assume (ODD:num->bool) (p:num) [7];
    ((prime:num->bool) (p:num) /\
     (ODD:num->bool) (p:num) /\
     (num_coprime:num#num->bool) (1,(p:num)) /\
     1 is_quadratic_residue (num_mod:num->num->num->bool) (p:num)
     ==> (1 EXP (((p:num) - 1) DIV 2) == (FACT:num->num) ((p:num) - 2))
         ((num_mod:num->num->num->bool) (p:num)))
    ==> (1 == (FACT:num->num) ((p:num) - 2))
        ((num_mod:num->num->num->bool) (p:num)) [8] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [is_quadratic_residue;
  COPRIME_SYM;
  COPRIME_1;
  CONG_REFL;
  EXP_ONE;
  CONG_SYM]),2,7;
    (1 == (FACT:num->num) ((p:num) - 2))
    ((num_mod:num->num->num->bool) (p:num)) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "1"; parse_term "p:num"] QUADRATIC_RESIDUE_FACT)),2,7,8;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),2,7,9;
  (1 == (FACT:num->num) ((p:num) - 2))
  ((num_mod:num->num->num->bool) (p:num)) [10]
    by MIZ3_HOL_BRANCHES [""] 2 (FIRST_ASSUM
  ((o) (DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC) (MATCH_MP PRIME_ODD))),2,3,6;
qed by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [CONG_SYM]),2,10;
|miz}));;

let WILSON_IMP = Miz3_inline.prove
 (`!p. prime(p) ==> (FACT(p - 1) == p - 1) (mod p)`,
  ("@binding:100/reciprocity.ml:382:4:WILSON_IMP:0", {miz|!(p:num).
    (prime:num->bool) (p:num)
    ==> ((FACT:num->num) ((p:num) - 1) == (p:num) - 1)
        ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  !(p:num).
      (prime:num->bool) (p:num)
      ==> ((SUC:num->num) ((p:num) - 2) * (FACT:num->num) ((p:num) - 2) ==
           (SUC:num->num) ((p:num) - 2))
          ((num_mod:num->num->num->bool) (p:num)) [2]
    by MESON_TAC [CONG_MULT; MULT_CLAUSES; WILSON_LEMMA; CONG_REFL];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [FACT; PRIME_GE_2; ARITH_RULE (parse_term "2 <= p ==> p - 1 = SUC(p - 2)")]),2;
|miz}));;

let WILSON = Miz3_inline.prove
 (`!p. ~(p = 1) ==> (prime p <=> (FACT(p - 1) == p - 1) (mod p))`,
  ("@binding:100/reciprocity.ml:387:4:WILSON:0", {miz|!(p:num).
    ~((p:num) = 1)
    ==> (prime:num->bool) (p:num) =
        ((FACT:num->num) ((p:num) - 1) == (p:num) - 1)
        ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  !(n:num).
      ~((n:num) = 1)
      ==> (prime:num->bool) (n:num) =
          ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
          ((num_mod:num->num->num->bool) (n:num)) [2]
  proof
    let n be num;
    ~((n:num) = 1)
    ==> (prime:num->bool) (n:num) =
        ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
        ((num_mod:num->num->num->bool) (n:num)) [3]
    proof
      assume ~((n:num) = 1) [4];
      (prime:num->bool) (n:num)
      ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
          ((num_mod:num->num->num->bool) (n:num)) [5]
        by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [WILSON_IMP]),4;
      !(p:num).
          (num_divides:num->num->bool) (p:num) (n:num)
          ==> (prime:num->bool) (p:num)
          ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
              ((num_mod:num->num->num->bool) (n:num))
          ==> (prime:num->bool) (n:num) [6]
      proof
        let p be num;
        assume (num_divides:num->num->bool) (p:num) (n:num) [7];
        assume (prime:num->bool) (p:num) [8];
        (n:num) = 0
        ==> (p:num) <= (n:num) \/ (n:num) = 0
        ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
            ((num_mod:num->num->num->bool) (n:num))
        ==> (prime:num->bool) (n:num) [9]
        proof
          assume (n:num) = 0 [10];
          (FACT:num->num) (0 - 1) = 0 - 1 ==> (prime:num->bool) 0 [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC NUM_REDUCE_CONV),8,7,10;
          ((FACT:num->num) (0 - 1) == 0 - 1)
          ((num_mod:num->num->num->bool) 0)
          ==> (prime:num->bool) 0 [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [CONG_MOD_0]),8,7,10,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,10,12;
        ~((n:num) = 0)
        ==> (p:num) <= (n:num) \/ (n:num) = 0
        ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
            ((num_mod:num->num->num->bool) (n:num))
        ==> (prime:num->bool) (n:num) [13]
        proof
          assume ~((n:num) = 0) [14];
          (n:num) = (p:num)
          ==> (p:num) < (n:num) \/ (p:num) = (n:num)
          ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
              ((num_mod:num->num->num->bool) (n:num))
          ==> (prime:num->bool) (n:num) [15]
          proof
            assume (n:num) = (p:num) [16];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,14,16;
          ~((n:num) = (p:num))
          ==> (p:num) < (n:num) \/ (p:num) = (n:num)
          ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
              ((num_mod:num->num->num->bool) (n:num))
          ==> (prime:num->bool) (n:num) [17]
          proof
            assume ~((n:num) = (p:num)) [18];
            ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
            ((num_mod:num->num->num->bool) (n:num))
            ==> (num_divides:num->num->bool) (p:num)
                ((FACT:num->num) ((n:num) - 1))
            ==> (prime:num->bool) (n:num) [19]
            proof
              assume ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
                     ((num_mod:num->num->num->bool) (n:num)) [20];
              ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
              ((num_mod:num->num->num->bool) (n:num)) /\
              (num_divides:num->num->bool) (p:num) (n:num) [21]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,14,18,20;
              ?(m:num).
                  ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
                  ((num_mod:num->num->num->bool) (m:num)) /\
                  (num_divides:num->num->bool) (p:num) (m:num) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n:num")),8,7,14,18,20,21;
              ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
              ((num_mod:num->num->num->bool) (p:num)) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_DIVIDES_MODULUS),8,7,14,18,20,22;
              (num_divides:num->num->bool) (p:num)
              ((FACT:num->num) ((n:num) - 1)) =
              (num_divides:num->num->bool) (p:num) ((n:num) - 1) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_DIVIDES),8,7,14,18,20,23;
              (num_divides:num->num->bool) (p:num) ((n:num) - 1)
              ==> (prime:num->bool) (n:num) [25]
              proof
                assume (num_divides:num->num->bool) (p:num)
                       ((n:num) - 1) [26];
                (num_divides:num->num->bool) (p:num) ((n:num) - 1) /\
                (num_divides:num->num->bool) (p:num) ((n:num) - 1 + 1) [27]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(n = 0) ==> n - 1 + 1 = n")]),8,7,14,18,20,26;
                ?(a:num).
                    (num_divides:num->num->bool) (p:num) (a:num) /\
                    (num_divides:num->num->bool) (p:num) ((a:num) + 1) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n - 1")),8,7,14,18,20,26,27;
                (num_divides:num->num->bool) (p:num) 1 [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_ADD_REVR),8,7,14,18,20,26,28;
                (p:num) = 1 ==> (prime:num->bool) (n:num) [30]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),8,7,14,18,20,26;
                (num_divides:num->num->bool) (p:num) 1
                ==> (prime:num->bool) (n:num) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIVIDES_ONE]),8,7,14,18,20,26,30;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p divides 1") MP_TAC),8,7,14,18,20,26,29,31;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p divides FACT(n - 1) <=> p divides (n - 1)")
  SUBST1_TAC),8,7,14,18,20,24,25;
            (num_divides:num->num->bool) (p:num)
            ((FACT:num->num) ((n:num) - 1))
            ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
                ((num_mod:num->num->num->bool) (n:num))
            ==> (prime:num->bool) (n:num) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th))),8,7,14,18,19;
            (p:num) <= (n:num) - 1
            ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
                ((num_mod:num->num->num->bool) (n:num))
            ==> (prime:num->bool) (n:num) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM DIVIDES_FACT_PRIME]),8,7,14,18,32;
            (p:num) < (n:num)
            ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
                ((num_mod:num->num->num->bool) (n:num))
            ==> (prime:num->bool) (n:num) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (MATCH_MP (ARITH_RULE (parse_term "x < y ==> x <= y - 1"))))),8,7,14,18,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,14,18,34;
          (p:num) < (n:num) \/ (p:num) = (n:num)
          ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
              ((num_mod:num->num->num->bool) (n:num))
          ==> (prime:num->bool) (n:num) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n:num = p")),8,7,14,15,17;
          (p:num) <= (n:num)
          ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
              ((num_mod:num->num->num->bool) (n:num))
          ==> (prime:num->bool) (n:num) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LE_LT]),8,7,14,35;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,14,36;
        (p:num) <= (n:num) \/ (n:num) = 0
        ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
            ((num_mod:num->num->num->bool) (n:num))
        ==> (prime:num->bool) (n:num) [37]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),8,7,9,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE))),8,7,37;
      (?(p:num).
           (prime:num->bool) (p:num) /\
           (num_divides:num->num->bool) (p:num) (n:num))
      ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
          ((num_mod:num->num->num->bool) (n:num))
      ==> (prime:num->bool) (n:num) [38]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)),6;
      ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
      ((num_mod:num->num->num->bool) (n:num))
      ==> (prime:num->bool) (n:num) [39]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP PRIME_FACTOR))),4,38;
    qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),4,5,39;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "n:num")),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Using Wilson's theorem we can get the Euler criterion.                    *)
(* ------------------------------------------------------------------------- *)

let EULER_CRITERION = Miz3_inline.prove
 (`!a p. prime p /\ coprime(a,p)
         ==> (a EXP ((p - 1) DIV 2) ==
              (if a is_quadratic_residue (mod p) then 1 else p - 1)) (mod p)`,
  ("@binding:100/reciprocity.ml:413:4:EULER_CRITERION:0", {miz|!(a:num) (p:num).
    (prime:num->bool) (p:num) /\
    (num_coprime:num#num->bool) ((a:num),(p:num))
    ==> ((a:num) EXP (((p:num) - 1) DIV 2) ==
         (if (a:num) is_quadratic_residue
             (num_mod:num->num->num->bool) (p:num)
          then 1
          else (p:num) - 1))
        ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  !(a:num) (p:num).
      (num_coprime:num#num->bool) ((a:num),(p:num))
      ==> (prime:num->bool) (p:num)
      ==> ((a:num) EXP (((p:num) - 1) DIV 2) ==
           (if (a:num) is_quadratic_residue
               (num_mod:num->num->num->bool) (p:num)
            then 1
            else (p:num) - 1))
          ((num_mod:num->num->num->bool) (p:num)) [2]
  proof
    let a p be num;
    assume (num_coprime:num#num->bool) ((a:num),(p:num)) [3];
    assume (prime:num->bool) (p:num) [4];
    (num_coprime:num#num->bool) ((a:num),2)
    ==> (prime:num->bool) 2
    ==> ((a:num) EXP ((2 - 1) DIV 2) ==
         (if (a:num) is_quadratic_residue
             (num_mod:num->num->num->bool) 2
          then 1
          else 2 - 1))
        ((num_mod:num->num->num->bool) 2) [5]
    proof
      assume (num_coprime:num#num->bool) ((a:num),2) [6];
      assume (prime:num->bool) 2 [7];
      ((a:num) EXP 0 ==
       (if (a:num) is_quadratic_residue (num_mod:num->num->num->bool) 2
        then 1
        else 1))
      ((num_mod:num->num->num->bool) 2) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [COND_ID; EXP; CONG_REFL]),7,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),7,6,8;
    (ODD:num->bool) (p:num)
    ==> ((a:num) EXP (((p:num) - 1) DIV 2) ==
         (if (a:num) is_quadratic_residue
             (num_mod:num->num->num->bool) (p:num)
          then 1
          else (p:num) - 1))
        ((num_mod:num->num->num->bool) (p:num)) [9]
    proof
      assume (ODD:num->bool) (p:num) [10];
      ((a:num) EXP (((p:num) - 1) DIV 2) ==
       (if (a:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (p:num)
        then 1
        else (p:num) - 1))
      ((num_mod:num->num->num->bool) (p:num)) [11] by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [WILSON_LEMMA;
  WILSON_IMP;
  CONG_TRANS;
  CONG_SYM;
  QUADRATIC_RESIDUE_FACT;
  QUADRATIC_NONRESIDUE_FACT]),4,3,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),4,3,10,11;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (FIRST_ASSUM
  ((o) (DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC) (MATCH_MP PRIME_ODD))),4,3,5,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Gauss's Lemma.                                                            *)
(* ------------------------------------------------------------------------- *)

let GAUSS_LEMMA_1 = Miz3_inline.prove
 (`prime p /\ coprime(a,p) /\ 2 * r + 1 = p
   ==> nproduct(1..r) (\x. let b = (a * x) MOD p in
                           if b <= r then b else p - b) =
       nproduct(1..r) (\x. x)`,
  ("@binding:100/reciprocity.ml:427:4:GAUSS_LEMMA_1:0", {miz|parameter a p r be num;
(prime:num->bool) (p:num) /\
(num_coprime:num#num->bool) ((a:num),(p:num)) /\
2 * (r:num) + 1 = (p:num)
==> (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
    (\(x:num).
         let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
         if (b:num) <= (r:num) then (b:num) else (p:num) - (b:num)) =
    (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
    (\(x:num). (x:num)) [1]
proof
  2 * (r:num) + 1 = (p:num)
  ==> (num_coprime:num#num->bool) ((a:num),(p:num))
  ==> (prime:num->bool) (p:num)
  ==> (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
      (\(x:num).
           let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
           if (b:num) <= (r:num) then (b:num) else (p:num) - (b:num)) =
      (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
      (\(x:num). (x:num)) [2]
  proof
    assume 2 * (r:num) + 1 = (p:num) [3];
    assume (num_coprime:num#num->bool) ((a:num),(p:num)) [4];
    assume (prime:num->bool) (p:num) [5];
    ~((p:num) = 0)
    ==> (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
        (\(x:num).
             let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
             if (b:num) <= (r:num) then (b:num) else (p:num) - (b:num)) =
        (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
        (\(x:num). (x:num)) [6]
    proof
      assume ~((p:num) = 0) [7];
      !(f:num->num).
          (\(x:num).
               let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
               if (b:num) <= (r:num)
               then (b:num)
               else (p:num) - (b:num)) =
          (f:num->num)
          ==> (!(x:num).
                   (x:num) IN 1..(r:num)
                   ==> (let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
                        if (b:num) <= (r:num)
                        then (b:num)
                        else (p:num) - (b:num)) IN
                       1..(r:num)) /\
              (!(x:num) (y:num).
                   (x:num) IN 1..(r:num) /\
                   (y:num) IN 1..(r:num) /\
                   (let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
                    if (b:num) <= (r:num)
                    then (b:num)
                    else (p:num) - (b:num)) =
                   (let (b:num) = ((a:num) * (y:num)) MOD (p:num) in
                    if (b:num) <= (r:num)
                    then (b:num)
                    else (p:num) - (b:num))
                   ==> (x:num) = (y:num)) [8]
      proof
        let f be num->num;
        assume (\(x:num).
                    let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
                    if (b:num) <= (r:num)
                    then (b:num)
                    else (p:num) - (b:num)) =
               (f:num->num) [9];
        !(x:num).
            (x:num) IN 1..(r:num)
            ==> (let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
                 if (b:num) <= (r:num)
                 then (b:num)
                 else (p:num) - (b:num)) IN
                1..(r:num) [10]
        proof
          let x be num;
          !(b:num).
              ((a:num) * (x:num)) MOD (p:num) = (b:num)
              ==> 1 <= (x:num) /\ (x:num) <= (r:num)
              ==> 1 <=
                  (let (b:num) = (b:num) in
                   if (b:num) <= (r:num)
                   then (b:num)
                   else (p:num) - (b:num)) /\
                  (if (b:num) <= (r:num)
                   then (b:num)
                   else (p:num) - (b:num)) <=
                  (r:num) [11]
          proof
            let b be num;
            assume ((a:num) * (x:num)) MOD (p:num) = (b:num) [12];
            (x:num) <= (r:num)
            ==> 1 <= (x:num)
            ==> 1 <=
                (if (b:num) <= (r:num)
                 then (b:num)
                 else (p:num) - (b:num)) [13]
            proof
              assume (x:num) <= (r:num) [14];
              assume 1 <= (x:num) [15];
              (b:num) <= (r:num) ==> ~((b:num) = 0) [16]
              proof
                assume (b:num) <= (r:num) [17];
                (num_divides:num->num->bool) (p:num) (a:num)
                ==> (F:bool) [18]
                proof
                  assume (num_divides:num->num->bool) (p:num) (a:num) [19];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [coprime; DIVIDES_REFL; PRIME_1]),5,4,3,7,9,12,15,14,17,19;
                (num_divides:num->num->bool) (p:num) (x:num)
                ==> (F:bool) [20]
                proof
                  assume (num_divides:num->num->bool) (p:num) (x:num) [21];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [DIVIDES_LE;
  ARITH_RULE (parse_term "~(1 <= 0)");
  ARITH_RULE (parse_term "~(2 * r + 1 <= i /\\ i <= r)")]),5,4,3,7,9,12,15,14,17,21;
                ~((num_divides:num->num->bool) (p:num) (a:num) \/
                  (num_divides:num->num->bool) (p:num) (x:num)) [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),5,4,3,7,9,12,15,14,17,18,20;
                ~(num_divides:num->num->bool) (p:num)
                 ((a:num) * (x:num)) [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PRIME_DIVPROD_EQ]),5,4,3,7,9,12,15,14,17,22;
                ~(((a:num) * (x:num)) MOD (p:num) = 0) [24]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM DIVIDES_MOD; PRIME_IMP_NZ]),5,4,3,7,9,12,15,14,17,23;
                ~((b:num) = 0) [25]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "b"),5,4,3,7,9,12,15,14,17,24;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,7,9,12,15,14,17,25;
              ~((b:num) <= (r:num)) ==> ~((p:num) - (b:num) = 0) [26]
              proof
                assume ~((b:num) <= (r:num)) [27];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVISION; NOT_LE; SUB_EQ_0; PRIME_0]),5,4,3,7,9,12,15,14,27;
              ~((if (b:num) <= (r:num)
                 then (b:num)
                 else (p:num) - (b:num)) =
                0) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,7,9,12,15,14,16,26;
              1 <=
              (if (b:num) <= (r:num)
               then (b:num)
               else (p:num) - (b:num)) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 <= x <=> ~(x = 0)")]),5,4,3,7,9,12,15,14,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,7,9,12,15,14,29;
            (x:num) <= (r:num)
            ==> 1 <= (x:num)
            ==> (if (b:num) <= (r:num)
                 then (b:num)
                 else (p:num) - (b:num)) <=
                (r:num) [30]
            proof
              assume (x:num) <= (r:num) [31];
              assume 1 <= (x:num) [32];
              (if (b:num) <= (r:num)
               then (b:num)
               else (2 * (r:num) + 1) - (b:num)) <=
              (r:num) [33]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,7,9,12,32,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "p"),5,4,3,7,9,12,32,31,33;
            1 <= (x:num) /\ (x:num) <= (r:num)
            ==> 1 <=
                (if (b:num) <= (r:num)
                 then (b:num)
                 else (p:num) - (b:num)) /\
                (if (b:num) <= (r:num)
                 then (b:num)
                 else (p:num) - (b:num)) <=
                (r:num) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),5,4,3,7,9,12,13,30;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),5,4,3,7,9,12,34;
          1 <= (x:num) /\ (x:num) <= (r:num)
          ==> 1 <=
              (let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
               if (b:num) <= (r:num)
               then (b:num)
               else (p:num) - (b:num)) /\
              (let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
               if (b:num) <= (r:num)
               then (b:num)
               else (p:num) - (b:num)) <=
              (r:num) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (LET_TAC),5,4,3,7,9,11;
          (x:num) IN 1..(r:num)
          ==> (let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
               if (b:num) <= (r:num)
               then (b:num)
               else (p:num) - (b:num)) IN
              1..(r:num) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_NUMSEG]),5,4,3,7,9,35;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXPAND_TAC "f"),5,4,3,7,9,36;
        (!(x:num).
             (x:num) IN 1..(r:num)
             ==> (if ((a:num) * (x:num)) MOD (p:num) <= (r:num)
                  then ((a:num) * (x:num)) MOD (p:num)
                  else (p:num) - ((a:num) * (x:num)) MOD (p:num)) IN
                 1..(r:num))
        ==> (!(x:num) (y:num).
                 (x:num) IN 1..(r:num) /\
                 (y:num) IN 1..(r:num) /\
                 (if ((a:num) * (x:num)) MOD (p:num) <= (r:num)
                  then ((a:num) * (x:num)) MOD (p:num)
                  else (p:num) - ((a:num) * (x:num)) MOD (p:num)) =
                 (if ((a:num) * (y:num)) MOD (p:num) <= (r:num)
                  then ((a:num) * (y:num)) MOD (p:num)
                  else (p:num) - ((a:num) * (y:num)) MOD (p:num))
                 ==> (x:num) = (y:num)) [37]
        proof
          assume !(x:num).
                     (x:num) IN 1..(r:num)
                     ==> (if ((a:num) * (x:num)) MOD (p:num) <= (r:num)
                          then ((a:num) * (x:num)) MOD (p:num)
                          else (p:num) -
                               ((a:num) * (x:num)) MOD (p:num)) IN
                         1..(r:num) [38];
          !(i:num) (j:num).
              (i:num) IN 1..(r:num) /\
              (j:num) IN 1..(r:num) /\
              (if ((a:num) * (i:num)) MOD (p:num) <= (r:num)
               then ((a:num) * (i:num)) MOD (p:num)
               else (p:num) - ((a:num) * (i:num)) MOD (p:num)) =
              (if ((a:num) * (j:num)) MOD (p:num) <= (r:num)
               then ((a:num) * (j:num)) MOD (p:num)
               else (p:num) - ((a:num) * (j:num)) MOD (p:num))
              ==> (i:num) = (j:num) [39]
          proof
            let i j be num;
            (if ((a:num) * (i:num)) MOD (p:num) <= (r:num)
             then ((a:num) * (i:num)) MOD (p:num)
             else (p:num) - ((a:num) * (i:num)) MOD (p:num)) =
            (if ((a:num) * (j:num)) MOD (p:num) <= (r:num)
             then ((a:num) * (j:num)) MOD (p:num)
             else (p:num) - ((a:num) * (j:num)) MOD (p:num))
            ==> (j:num) <= (r:num)
            ==> 1 <= (j:num)
            ==> (i:num) <= (r:num)
            ==> 1 <= (i:num)
            ==> (i:num) = (j:num) [40]
            proof
              assume (if ((a:num) * (i:num)) MOD (p:num) <= (r:num)
                      then ((a:num) * (i:num)) MOD (p:num)
                      else (p:num) - ((a:num) * (i:num)) MOD (p:num)) =
                     (if ((a:num) * (j:num)) MOD (p:num) <= (r:num)
                      then ((a:num) * (j:num)) MOD (p:num)
                      else (p:num) - ((a:num) * (j:num)) MOD (p:num)) [41];
              assume (j:num) <= (r:num) [42];
              assume 1 <= (j:num) [43];
              assume (i:num) <= (r:num) [44];
              assume 1 <= (i:num) [45];
              ((a:num) * (i:num)) MOD (p:num) =
              ((a:num) * (j:num)) MOD (p:num)
              ==> ((a:num) * (i:num) == (a:num) * (j:num))
                  ((num_mod:num->num->num->bool) (p:num)) [46]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CONG]),5,4,3,7,9,38,45,44,43,42;
              (num_divides:num->num->bool) (p:num) (a:num)
              ==> ((a:num) * (i:num) == (a:num) * (j:num))
                  ((num_mod:num->num->num->bool) (p:num)) [47]
              proof
                assume (num_divides:num->num->bool) (p:num) (a:num) [48];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [coprime; DIVIDES_REFL; PRIME_1]),5,4,3,7,9,38,45,44,43,42,48;
              (num_divides:num->num->bool) (p:num) ((i:num) + (j:num))
              ==> ((a:num) * (i:num) == (a:num) * (j:num))
                  ((num_mod:num->num->num->bool) (p:num)) [49]
              proof
                assume (num_divides:num->num->bool) (p:num)
                       ((i:num) + (j:num)) [50];
                2 * (r:num) + 1 = (p:num)
                ==> (j:num) <= (r:num)
                ==> (i:num) <= (r:num)
                ==> (p:num) <= (i:num) + (j:num)
                ==> ((a:num) * (i:num) == (a:num) * (j:num))
                    ((num_mod:num->num->num->bool) (p:num)) [51]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),5,4,7,9,38,45,43,50;
                (p:num) <= (i:num) + (j:num)
                ==> ((a:num) * (i:num) == (a:num) * (j:num))
                    ((num_mod:num->num->num->bool) (p:num)) [52]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "i <= r"; parse_term "j <= r"; parse_term "2 * r + 1 = p"]),5,4,3,7,9,38,45,44,43,42,50,51;
                (p:num) <= (i:num) + (j:num) \/ (i:num) + (j:num) = 0
                ==> ((a:num) * (i:num) == (a:num) * (j:num))
                    ((num_mod:num->num->num->bool) (p:num)) [53]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "1 <= i ==> ~(i + j = 0)")]),5,4,3,7,9,38,45,44,43,42,50,52;
                ((a:num) * (i:num) == (a:num) * (j:num))
                ((num_mod:num->num->num->bool) (p:num)) [54]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE))),5,4,3,7,9,38,45,44,43,42,50,53;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,7,9,38,45,44,43,42,50,54;
              (num_divides:num->num->bool) (p:num) (a:num) \/
              (num_divides:num->num->bool) (p:num) ((i:num) + (j:num))
              ==> ((a:num) * (i:num) == (a:num) * (j:num))
                  ((num_mod:num->num->num->bool) (p:num)) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),5,4,3,7,9,38,45,44,43,42,47,49;
              (num_divides:num->num->bool) (p:num)
              ((a:num) * (i:num) + (a:num) * (j:num)) =
              (num_divides:num->num->bool) (p:num) (p:num)
              ==> ((a:num) * (i:num) == (a:num) * (j:num))
                  ((num_mod:num->num->num->bool) (p:num)) [56]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM LEFT_ADD_DISTRIB; PRIME_DIVPROD_EQ; DIVIDES_REFL]),5,4,3,7,9,38,45,44,43,42,55;
              ((a:num) * (i:num) + (a:num) * (j:num) == (p:num))
              ((num_mod:num->num->num->bool) (p:num))
              ==> ((a:num) * (i:num) == (a:num) * (j:num))
                  ((num_mod:num->num->num->bool) (p:num)) [57]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CONG_DIVIDES))),5,4,3,7,9,38,45,44,43,42,56;
              ((a:num) * (i:num) + (a:num) * (j:num)) MOD (p:num) =
              (p:num) MOD (p:num)
              ==> ((a:num) * (i:num) == (a:num) * (j:num))
                  ((num_mod:num->num->num->bool) (p:num)) [58]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM CONG]),5,4,3,7,9,38,45,44,43,42,57;
              (((a:num) * (i:num)) MOD (p:num) +
               ((a:num) * (j:num)) MOD (p:num)) MOD
              (p:num) =
              (p:num) MOD (p:num)
              ==> ((a:num) * (i:num) == (a:num) * (j:num))
                  ((num_mod:num->num->num->bool) (p:num)) [59]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MOD_ADD_MOD]),5,4,3,7,9,38,45,44,43,42,58;
              ((a:num) * (i:num)) MOD (p:num) +
              ((a:num) * (j:num)) MOD (p:num) =
              (p:num)
              ==> ((a:num) * (i:num) == (a:num) * (j:num))
                  ((num_mod:num->num->num->bool) (p:num)) [60] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (C AP_THM (parse_term "p:num")))
     (AP_TERM (parse_term "(MOD)")))),5,4,3,7,9,38,45,44,43,42,59;
              ((a:num) * (i:num)) MOD (p:num) =
              ((a:num) * (j:num)) MOD (p:num) \/
              ((a:num) * (i:num)) MOD (p:num) +
              ((a:num) * (j:num)) MOD (p:num) =
              (p:num)
              ==> ((a:num) * (i:num) == (a:num) * (j:num))
                  ((num_mod:num->num->num->bool) (p:num)) [61]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),5,4,3,7,9,38,45,44,43,42,46,60;
              (((a:num) * (i:num)) MOD (p:num) < (p:num) /\
               ((a:num) * (j:num)) MOD (p:num) < (p:num)
               ==> ((a:num) * (i:num)) MOD (p:num) =
                   ((a:num) * (j:num)) MOD (p:num) \/
                   ((a:num) * (i:num)) MOD (p:num) +
                   ((a:num) * (j:num)) MOD (p:num) =
                   (p:num))
              ==> (num_coprime:num#num->bool) ((a:num),(p:num)) /\
                  ((a:num) * (i:num) == (a:num) * (j:num))
                  ((num_mod:num->num->num->bool) (p:num)) [62]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVISION]),5,4,3,7,9,38,45,44,43,42,61;
              (num_coprime:num#num->bool) ((a:num),(p:num)) /\
              ((a:num) * (i:num) == (a:num) * (j:num))
              ((num_mod:num->num->num->bool) (p:num)) [63]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (MATCH_MP
        (ARITH_RULE
           (parse_term
              "(if a then x else p - x) = (if b then y else p - y) ==> x < p /\\ y < p\n    ==> x = y \\/ x + y = p"))))),5,4,3,7,9,38,45,44,43,42,41,62;
              ?(a:num).
                  (num_coprime:num#num->bool) ((a:num),(p:num)) /\
                  ((a:num) * (i:num) == (a:num) * (j:num))
                  ((num_mod:num->num->num->bool) (p:num)) [64]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a:num")),5,4,3,7,9,38,45,44,43,42,41,63;
              ((i:num) == (j:num))
              ((num_mod:num->num->num->bool) (p:num)) [65]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_MULT_LCANCEL),5,4,3,7,9,38,45,44,43,42,41,64;
              (i:num) < (p:num) /\
              (j:num) < (p:num) /\
              ((i:num) == (j:num))
              ((num_mod:num->num->num->bool) (p:num)) [66] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (thenl_ CONJ_TAC
     [ASM_MESON_TAC [ARITH_RULE (parse_term "i <= r ==> i < 2 * r + 1")];
     ALL_TAC])),5,4,3,7,9,38,45,44,43,42,41,65;
              ?(n:num).
                  (i:num) < (n:num) /\
                  (j:num) < (n:num) /\
                  ((i:num) == (j:num))
                  ((num_mod:num->num->num->bool) (n:num)) [67]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:num")),5,4,3,7,9,38,45,44,43,42,41,66;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_IMP_EQ),5,4,3,7,9,38,45,44,43,42,41,67;
            (1 <= (i:num) /\ (i:num) <= (r:num)) /\
            (1 <= (j:num) /\ (j:num) <= (r:num)) /\
            (if ((a:num) * (i:num)) MOD (p:num) <= (r:num)
             then ((a:num) * (i:num)) MOD (p:num)
             else (p:num) - ((a:num) * (i:num)) MOD (p:num)) =
            (if ((a:num) * (j:num)) MOD (p:num) <= (r:num)
             then ((a:num) * (j:num)) MOD (p:num)
             else (p:num) - ((a:num) * (j:num)) MOD (p:num))
            ==> (i:num) = (j:num) [68]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,7,9,38,40;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_NUMSEG]),5,4,3,7,9,38,68;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "i:num"; parse_term "j:num"]),5,4,3,7,9,38,39;
        (!(x:num).
             (x:num) IN 1..(r:num)
             ==> (let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
                  if (b:num) <= (r:num)
                  then (b:num)
                  else (p:num) - (b:num)) IN
                 1..(r:num))
        ==> (!(x:num) (y:num).
                 (x:num) IN 1..(r:num) /\
                 (y:num) IN 1..(r:num) /\
                 (let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
                  if (b:num) <= (r:num)
                  then (b:num)
                  else (p:num) - (b:num)) =
                 (let (b:num) = ((a:num) * (y:num)) MOD (p:num) in
                  if (b:num) <= (r:num)
                  then (b:num)
                  else (p:num) - (b:num))
                 ==> (x:num) = (y:num)) [69]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),5,4,3,7,9,37;
        (!(x:num).
             (x:num) IN 1..(r:num)
             ==> (let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
                  if (b:num) <= (r:num)
                  then (b:num)
                  else (p:num) - (b:num)) IN
                 1..(r:num)) /\
        ((!(x:num).
              (x:num) IN 1..(r:num)
              ==> (let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
                   if (b:num) <= (r:num)
                   then (b:num)
                   else (p:num) - (b:num)) IN
                  1..(r:num))
         ==> (!(x:num) (y:num).
                  (x:num) IN 1..(r:num) /\
                  (y:num) IN 1..(r:num) /\
                  (let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
                   if (b:num) <= (r:num)
                   then (b:num)
                   else (p:num) - (b:num)) =
                  (let (b:num) = ((a:num) * (y:num)) MOD (p:num) in
                   if (b:num) <= (r:num)
                   then (b:num)
                   else (p:num) - (b:num))
                  ==> (x:num) = (y:num))) [70]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,9,10,69;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))),5,4,3,7,9,70;
      (!(x:num).
           (x:num) IN 1..(r:num)
           ==> (let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
                if (b:num) <= (r:num)
                then (b:num)
                else (p:num) - (b:num)) IN
               1..(r:num)) /\
      (!(x:num) (y:num).
           (x:num) IN 1..(r:num) /\
           (y:num) IN 1..(r:num) /\
           (let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
            if (b:num) <= (r:num) then (b:num) else (p:num) - (b:num)) =
           (let (b:num) = ((a:num) * (y:num)) MOD (p:num) in
            if (b:num) <= (r:num) then (b:num) else (p:num) - (b:num))
           ==> (x:num) = (y:num)) [71]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "f = \\x. let b = (a * x) MOD p in\n                      if b <= r then b else p - b")),5,4,3,7,8;
      (FINITE:(num->bool)->bool) (1..(r:num)) /\
      (!(x:num).
           (x:num) IN 1..(r:num)
           ==> (\(x:num).
                    let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
                    if (b:num) <= (r:num)
                    then (b:num)
                    else (p:num) - (b:num))
               (x:num) IN
               1..(r:num)) /\
      (!(x:num) (y:num).
           (x:num) IN 1..(r:num) /\
           (y:num) IN 1..(r:num) /\
           (\(x:num).
                let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
                if (b:num) <= (r:num)
                then (b:num)
                else (p:num) - (b:num))
           (x:num) =
           (\(x:num).
                let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
                if (b:num) <= (r:num)
                then (b:num)
                else (p:num) - (b:num))
           (y:num)
           ==> (x:num) = (y:num)) [72]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG])),5,4,3,7,71;
      (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
      ((\(x:num). (x:num)) o
       (\(x:num).
            let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
            if (b:num) <= (r:num) then (b:num) else (p:num) - (b:num))) =
      (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
      (\(x:num). (x:num)) [73]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC NPRODUCT_INJECTION),5,4,3,7,72;
      (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
      ((I:num->num) o
       (\(x:num).
            let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
            if (b:num) <= (r:num) then (b:num) else (p:num) - (b:num))) =
      (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
      (\(x:num). (x:num)) [74]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [I_DEF]),5,4,3,7,73;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [SYM (CONJUNCT1 (SPEC_ALL I_O_ID))]),5,4,3,7,74;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP PRIME_IMP_NZ))),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let GAUSS_LEMMA_2 = Miz3_inline.prove
 (`prime p /\ coprime(a,p) /\ 2 * r + 1 = p
   ==> (nproduct(1..r) (\x. let b = (a * x) MOD p in
                            if b <= r then b else p - b) ==
        (p - 1) EXP (CARD {x | x IN 1..r /\ r < (a * x) MOD p}) *
        a EXP r * nproduct(1..r) (\x. x)) (mod p)`,
  ("@binding:100/reciprocity.ml:469:4:GAUSS_LEMMA_2:0", {miz|parameter a r p be num;
(prime:num->bool) (p:num) /\
(num_coprime:num#num->bool) ((a:num),(p:num)) /\
2 * (r:num) + 1 = (p:num)
==> ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
     (\(x:num).
          let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
          if (b:num) <= (r:num) then (b:num) else (p:num) - (b:num)) ==
     ((p:num) - 1) EXP
     (CARD:(num->bool)->num)
     {(x:num) | (x:num) IN 1..(r:num) /\
                (r:num) < ((a:num) * (x:num)) MOD (p:num)} *
     (a:num) EXP (r:num) *
     (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
     (\(x:num). (x:num)))
    ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  2 * (r:num) + 1 = (p:num)
  ==> (num_coprime:num#num->bool) ((a:num),(p:num))
  ==> (prime:num->bool) (p:num)
  ==> ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num).
            let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
            if (b:num) <= (r:num) then (b:num) else (p:num) - (b:num)) ==
       ((p:num) - 1) EXP
       (CARD:(num->bool)->num)
       {(x:num) | (x:num) IN 1..(r:num) /\
                  (r:num) < ((a:num) * (x:num)) MOD (p:num)} *
       (a:num) EXP (r:num) *
       (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). (x:num)))
      ((num_mod:num->num->num->bool) (p:num)) [2]
  proof
    assume 2 * (r:num) + 1 = (p:num) [3];
    assume (num_coprime:num#num->bool) ((a:num),(p:num)) [4];
    assume (prime:num->bool) (p:num) [5];
    !(s:num->bool).
        {(x:num) | (x:num) IN 1..(r:num) /\
                   ((a:num) * (x:num)) MOD (p:num) <= (r:num)} =
        (s:num->bool)
        ==> ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
             (\(x:num).
                  let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
                  if (b:num) <= (r:num)
                  then (b:num)
                  else (p:num) - (b:num)) ==
             ((p:num) - 1) EXP
             (CARD:(num->bool)->num)
             {(x:num) | (x:num) IN 1..(r:num) /\
                        (r:num) < ((a:num) * (x:num)) MOD (p:num)} *
             (a:num) EXP (r:num) *
             (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
             (\(x:num). (x:num)))
            ((num_mod:num->num->num->bool) (p:num)) [6]
    proof
      let s be num->bool;
      assume {(x:num) | (x:num) IN 1..(r:num) /\
                        ((a:num) * (x:num)) MOD (p:num) <= (r:num)} =
             (s:num->bool) [7];
      !(i:num).
          1 <= (i:num) /\ (i:num) <= (r:num)
          ==> ((let (b:num) = ((a:num) * (i:num)) MOD (p:num) in
                if (b:num) <= (r:num)
                then (b:num)
                else (p:num) - (b:num)) ==
               (if (i:num) IN (s:num->bool) then 1 else (p:num) - 1) *
               ((a:num) * (i:num)) MOD (p:num))
              ((num_mod:num->num->num->bool) (p:num)) [8]
      proof
        let i be num;
        (i:num) <= (r:num)
        ==> 1 <= (i:num)
        ==> ((let (b:num) = ((a:num) * (i:num)) MOD (p:num) in
              if (b:num) <= (r:num) then (b:num) else (p:num) - (b:num)) ==
             (if (i:num) IN (s:num->bool) then 1 else (p:num) - 1) *
             ((a:num) * (i:num)) MOD (p:num))
            ((num_mod:num->num->num->bool) (p:num)) [9]
        proof
          assume (i:num) <= (r:num) [10];
          assume 1 <= (i:num) [11];
          !(b:num).
              ((a:num) * (i:num)) MOD (p:num) = (b:num)
              ==> ((if (b:num) <= (r:num)
                    then (b:num)
                    else (p:num) - (b:num)) ==
                   (if (i:num) IN (s:num->bool) then 1 else (p:num) - 1) *
                   (b:num))
                  ((num_mod:num->num->num->bool) (p:num)) [12]
          proof
            let b be num;
            assume ((a:num) * (i:num)) MOD (p:num) = (b:num) [13];
            (b:num) <= (r:num)
            ==> ((b:num) ==
                 (if (T:bool) then 1 else (p:num) - 1) * (b:num))
                ((num_mod:num->num->num->bool) (p:num)) [14]
            proof
              assume (b:num) <= (r:num) [15];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; CONG_REFL]),5,4,3,7,11,10,13,15;
            ~((b:num) <= (r:num))
            ==> ((p:num) - (b:num) ==
                 (if (F:bool) then 1 else (p:num) - 1) * (b:num))
                ((num_mod:num->num->num->bool) (p:num)) [16]
            proof
              assume ~((b:num) <= (r:num)) [17];
              (p:num) + (p:num) * (b:num) =
              (p:num) * (b:num) + (p:num) * 1 [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,7,11,10,13,17;
              ?(q1:num) (q2:num).
                  (p:num) + (p:num) * (q1:num) =
                  (p:num) * (b:num) + (p:num) * (q2:num) [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "b:num"; parse_term "1"]),5,4,3,7,11,10,13,17,18;
              (a:num) * (i:num) =
              ((a:num) * (i:num)) DIV (p:num) * (p:num) + (b:num) /\
              (b:num) < (p:num)
              ==> (?(q1:num) (q2:num).
                       (p:num) + (p:num) * (q1:num) =
                       (p:num) * (b:num) + (p:num) * (q2:num)) [20]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,4,3,7,11,10,13,17,19;
              (a:num) * (i:num) =
              ((a:num) * (i:num)) DIV (p:num) * (p:num) +
              ((a:num) * (i:num)) MOD (p:num) /\
              ((a:num) * (i:num)) MOD (p:num) < (p:num)
              ==> ((p:num) == (p:num) * (b:num))
                  ((num_mod:num->num->num->bool) (p:num)) /\
                  (b:num) <= (p:num) [21]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LT_IMP_LE; cong; nat_mod]),5,4,3,7,11,10,13,17,20;
              2 <= (p:num)
              ==> ((p:num) == (p:num) * (b:num))
                  ((num_mod:num->num->num->bool) (p:num)) /\
                  (b:num) <= (p:num) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) ((o) MP_TAC (SPEC (parse_term "a * i:num"))) (MATCH_MP DIVISION))
     (MATCH_MP (ARITH_RULE (parse_term "2 <= p ==> ~(p = 0)"))))),5,4,3,7,11,10,13,17,21;
              ((p:num) == (p:num) * (b:num))
              ((num_mod:num->num->num->bool) (p:num)) /\
              (b:num) <= (p:num) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP PRIME_GE_2))),5,4,3,7,11,10,13,17,22;
              ((p:num) == (p:num) * (b:num))
              ((num_mod:num->num->num->bool) (p:num)) /\
              (b:num) <= (p:num) /\
              (1 <= (p:num) \/ (b:num) = 0) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "b <= p /\\ (1 <= p \\/ b = 0) <=> b <= p")]),5,4,3,7,11,10,13,17,23;
              ((p:num) == (p:num) * (b:num))
              ((num_mod:num->num->num->bool) (p:num)) /\
              ((b:num) == 1 * (b:num))
              ((num_mod:num->num->num->bool) (p:num)) /\
              (b:num) <= (p:num) /\
              1 * (b:num) <= (p:num) * (b:num) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_MULT_RCANCEL; MULT_CLAUSES; CONG_REFL]),5,4,3,7,11,10,13,17,24;
              ((p:num) - (b:num) == (p:num) * (b:num) - 1 * (b:num))
              ((num_mod:num->num->num->bool) (p:num)) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_SUB),5,4,3,7,11,10,13,17,25;
              ((p:num) - (b:num) == ((p:num) - 1) * (b:num))
              ((num_mod:num->num->num->bool) (p:num)) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_SUB_DISTRIB]),5,4,3,7,11,10,13,17,26;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; CONG_REFL]),5,4,3,7,11,10,13,17,27;
            ((if (b:num) <= (r:num) then (b:num) else (p:num) - (b:num)) ==
             (if (b:num) <= (r:num) then 1 else (p:num) - 1) * (b:num))
            ((num_mod:num->num->num->bool) (p:num)) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,7,11,10,13,14,16;
            ((if (b:num) <= (r:num) then (b:num) else (p:num) - (b:num)) ==
             (if (i:num) IN 1..(r:num) /\
                 ((a:num) * (i:num)) MOD (p:num) <= (r:num)
              then 1
              else (p:num) - 1) *
             (b:num))
            ((num_mod:num->num->num->bool) (p:num)) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_NUMSEG]),5,4,3,7,11,10,13,28;
            ((if (b:num) <= (r:num) then (b:num) else (p:num) - (b:num)) ==
             (if (i:num) IN
                 {(x:num) | (x:num) IN 1..(r:num) /\
                            ((a:num) * (x:num)) MOD (p:num) <= (r:num)}
              then 1
              else (p:num) - 1) *
             (b:num))
            ((num_mod:num->num->num->bool) (p:num)) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),5,4,3,7,11,10,13,29;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "s"),5,4,3,7,11,10,13,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (LET_TAC),5,4,3,7,11,10,12;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,7,9;
      !(x:num).
          1 <= (x:num) /\ (x:num) <= (r:num)
          ==> ((let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
                if (b:num) <= (r:num)
                then (b:num)
                else (p:num) - (b:num)) ==
               (if (x:num) IN (s:num->bool) then 1 else (p:num) - 1) *
               ((a:num) * (x:num)) MOD (p:num))
              ((num_mod:num->num->num->bool) (p:num)) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "i:num")),5,4,3,7,8;
      (FINITE:(num->bool)->bool) (1..(r:num)) /\
      (!(x:num).
           (x:num) IN 1..(r:num)
           ==> ((\(x:num).
                     let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
                     if (b:num) <= (r:num)
                     then (b:num)
                     else (p:num) - (b:num))
                (x:num) ==
                (\(x:num).
                     (if (x:num) IN (s:num->bool)
                      then 1
                      else (p:num) - 1) *
                     ((a:num) * (x:num)) MOD (p:num))
                (x:num))
               ((num_mod:num->num->num->bool) (p:num))) [32]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG])),5,4,3,7,31;
      ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num).
            let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
            if (b:num) <= (r:num) then (b:num) else (p:num) - (b:num)) ==
       (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num).
            (if (x:num) IN (s:num->bool) then 1 else (p:num) - 1) *
            ((a:num) * (x:num)) MOD (p:num)))
      ((num_mod:num->num->num->bool) (p:num)) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_NPRODUCT),5,4,3,7,32;
      !(x:num).
          ((x:num) IN 1..(r:num) /\
           ~((x:num) IN 1..(r:num) /\
             ((a:num) * (x:num)) MOD (p:num) <= (r:num))) =
          ((x:num) IN 1..(r:num) /\
           (r:num) < ((a:num) * (x:num)) MOD (p:num)) [34]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [NOT_LT]),5,4,3,7;
      {(x:num) | (x:num) IN 1..(r:num) /\
                 ~((x:num) IN
                   {(x:num) | (x:num) IN 1..(r:num) /\
                              ((a:num) * (x:num)) MOD (p:num) <=
                              (r:num)})} =
      {(x:num) | (x:num) IN 1..(r:num) /\
                 (r:num) < ((a:num) * (x:num)) MOD (p:num)} [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),5,4,3,7,34;
      {(x:num) | (x:num) IN 1..(r:num) /\ ~((x:num) IN (s:num->bool))} =
      {(x:num) | (x:num) IN 1..(r:num) /\
                 (r:num) < ((a:num) * (x:num)) MOD (p:num)} [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXPAND_TAC "s"),5,4,3,7,35;
      (CARD:(num->bool)->num)
      {(x:num) | (x:num) IN 1..(r:num) /\ ~((x:num) IN (s:num->bool))} =
      (CARD:(num->bool)->num)
      {(x:num) | (x:num) IN 1..(r:num) /\
                 (r:num) < ((a:num) * (x:num)) MOD (p:num)} [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,7,36;
      ((p:num) - 1) EXP
      (CARD:(num->bool)->num)
      {(x:num) | (x:num) IN 1..(r:num) /\ ~((x:num) IN (s:num->bool))} =
      ((p:num) - 1) EXP
      (CARD:(num->bool)->num)
      {(x:num) | (x:num) IN 1..(r:num) /\
                 (r:num) < ((a:num) * (x:num)) MOD (p:num)} [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,7,37;
      (((p:num) - 1) EXP
       (CARD:(num->bool)->num)
       {(x:num) | (x:num) IN 1..(r:num) /\ ~((x:num) IN (s:num->bool))} ==
       ((p:num) - 1) EXP
       (CARD:(num->bool)->num)
       {(x:num) | (x:num) IN 1..(r:num) /\
                  (r:num) < ((a:num) * (x:num)) MOD (p:num)})
      ((num_mod:num->num->num->bool) (p:num)) [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP_CONG),5,4,3,7,38;
      ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num).
            if ~((x:num) IN (s:num->bool)) then (p:num) - 1 else 1) ==
       ((p:num) - 1) EXP
       (CARD:(num->bool)->num)
       {(x:num) | (x:num) IN 1..(r:num) /\
                  (r:num) < ((a:num) * (x:num)) MOD (p:num)})
      ((num_mod:num->num->num->bool) (p:num)) [40]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [NPRODUCT_DELTA_CONST; FINITE_NUMSEG]),5,4,3,7,39;
      ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). if (x:num) IN (s:num->bool) then 1 else (p:num) - 1) ==
       ((p:num) - 1) EXP
       (CARD:(num->bool)->num)
       {(x:num) | (x:num) IN 1..(r:num) /\
                  (r:num) < ((a:num) * (x:num)) MOD (p:num)})
      ((num_mod:num->num->num->bool) (p:num)) [41]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM COND_SWAP]),5,4,3,7,40;
      ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). ((a:num) * (x:num)) MOD (p:num)) ==
       (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). (a:num) * (x:num)))
      ((num_mod:num->num->num->bool) (p:num)) [42]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [CONG_MOD; PRIME_IMP_NZ; CONG_NPRODUCT; FINITE_NUMSEG]),5,4,3,7;
      ((a:num) EXP (r:num) *
       (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). (x:num)) ==
       (a:num) EXP (r:num) *
       (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). (x:num)))
      ((num_mod:num->num->num->bool) (p:num)) [43]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [CONG_REFL]),5,4,3,7;
      ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). (a:num) * (x:num)) ==
       (a:num) EXP (r:num) *
       (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). (x:num)))
      ((num_mod:num->num->num->bool) (p:num)) [44]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [NPRODUCT_MUL; FINITE_NUMSEG; NPRODUCT_CONST; CARD_NUMSEG_1]),5,4,3,7,43;
      ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). ((a:num) * (x:num)) MOD (p:num)) ==
       (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). (a:num) * (x:num)))
      ((num_mod:num->num->num->bool) (p:num)) /\
      ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). (a:num) * (x:num)) ==
       (a:num) EXP (r:num) *
       (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). (x:num)))
      ((num_mod:num->num->num->bool) (p:num)) [45]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,42,44;
      ?(y:num).
          ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
           (\(x:num). ((a:num) * (x:num)) MOD (p:num)) ==
           (y:num))
          ((num_mod:num->num->num->bool) (p:num)) /\
          ((y:num) ==
           (a:num) EXP (r:num) *
           (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
           (\(x:num). (x:num)))
          ((num_mod:num->num->num->bool) (p:num)) [46]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "nproduct(1..r) (\\x. a * x)")),5,4,3,7,45;
      ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). ((a:num) * (x:num)) MOD (p:num)) ==
       (a:num) EXP (r:num) *
       (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). (x:num)))
      ((num_mod:num->num->num->bool) (p:num)) [47]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_TRANS),5,4,3,7,46;
      ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). if (x:num) IN (s:num->bool) then 1 else (p:num) - 1) ==
       ((p:num) - 1) EXP
       (CARD:(num->bool)->num)
       {(x:num) | (x:num) IN 1..(r:num) /\
                  (r:num) < ((a:num) * (x:num)) MOD (p:num)})
      ((num_mod:num->num->num->bool) (p:num)) /\
      ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). ((a:num) * (x:num)) MOD (p:num)) ==
       (a:num) EXP (r:num) *
       (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). (x:num)))
      ((num_mod:num->num->num->bool) (p:num)) [48]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,41,47;
      ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). if (x:num) IN (s:num->bool) then 1 else (p:num) - 1) *
       (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). ((a:num) * (x:num)) MOD (p:num)) ==
       ((p:num) - 1) EXP
       (CARD:(num->bool)->num)
       {(x:num) | (x:num) IN 1..(r:num) /\
                  (r:num) < ((a:num) * (x:num)) MOD (p:num)} *
       (a:num) EXP (r:num) *
       (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). (x:num)))
      ((num_mod:num->num->num->bool) (p:num)) [49]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_MULT),5,4,3,7,48;
      ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num).
            (if (x:num) IN (s:num->bool) then 1 else (p:num) - 1) *
            ((a:num) * (x:num)) MOD (p:num)) ==
       ((p:num) - 1) EXP
       (CARD:(num->bool)->num)
       {(x:num) | (x:num) IN 1..(r:num) /\
                  (r:num) < ((a:num) * (x:num)) MOD (p:num)} *
       (a:num) EXP (r:num) *
       (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). (x:num)))
      ((num_mod:num->num->num->bool) (p:num)) [50]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [NPRODUCT_MUL; FINITE_NUMSEG]),5,4,3,7,49;
      ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num).
            let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
            if (b:num) <= (r:num) then (b:num) else (p:num) - (b:num)) ==
       (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num).
            (if (x:num) IN (s:num->bool) then 1 else (p:num) - 1) *
            ((a:num) * (x:num)) MOD (p:num)))
      ((num_mod:num->num->num->bool) (p:num)) /\
      ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num).
            (if (x:num) IN (s:num->bool) then 1 else (p:num) - 1) *
            ((a:num) * (x:num)) MOD (p:num)) ==
       ((p:num) - 1) EXP
       (CARD:(num->bool)->num)
       {(x:num) | (x:num) IN 1..(r:num) /\
                  (r:num) < ((a:num) * (x:num)) MOD (p:num)} *
       (a:num) EXP (r:num) *
       (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
       (\(x:num). (x:num)))
      ((num_mod:num->num->num->bool) (p:num)) [51]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,33,50;
      ?(y:num).
          ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
           (\(x:num).
                let (b:num) = ((a:num) * (x:num)) MOD (p:num) in
                if (b:num) <= (r:num)
                then (b:num)
                else (p:num) - (b:num)) ==
           (y:num))
          ((num_mod:num->num->num->bool) (p:num)) /\
          ((y:num) ==
           ((p:num) - 1) EXP
           (CARD:(num->bool)->num)
           {(x:num) | (x:num) IN 1..(r:num) /\
                      (r:num) < ((a:num) * (x:num)) MOD (p:num)} *
           (a:num) EXP (r:num) *
           (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
           (\(x:num). (x:num)))
          ((num_mod:num->num->num->bool) (p:num)) [52]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "nproduct(1..r) (\\x. (if x IN s then 1 else p - 1) * (a * x) MOD p)")),5,4,3,7,51;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_TRANS),5,4,3,7,52;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABBREV_TAC (parse_term "s = {x | x IN 1..r /\\ (a * x) MOD p <= r}")),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let GAUSS_LEMMA_3 = Miz3_inline.prove
 (`prime p /\ coprime(a,p) /\ 2 * r + 1 = p
   ==> ((p - 1) EXP CARD {x | x IN 1..r /\ r < (a * x) MOD p} *
        (if a is_quadratic_residue mod p then 1 else p - 1) == 1) (mod p)`,
  ("@binding:100/reciprocity.ml:509:4:GAUSS_LEMMA_3:0", {miz|parameter r a p be num;
(prime:num->bool) (p:num) /\
(num_coprime:num#num->bool) ((a:num),(p:num)) /\
2 * (r:num) + 1 = (p:num)
==> (((p:num) - 1) EXP
     (CARD:(num->bool)->num)
     {(x:num) | (x:num) IN 1..(r:num) /\
                (r:num) < ((a:num) * (x:num)) MOD (p:num)} *
     (if (a:num) is_quadratic_residue
         (num_mod:num->num->num->bool) (p:num)
      then 1
      else (p:num) - 1) ==
     1)
    ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  2 * (r:num) + 1 = (p:num)
  ==> (num_coprime:num#num->bool) ((a:num),(p:num))
  ==> (prime:num->bool) (p:num)
  ==> (((p:num) - 1) EXP
       (CARD:(num->bool)->num)
       {(x:num) | (x:num) IN 1..(r:num) /\
                  (r:num) < ((a:num) * (x:num)) MOD (p:num)} *
       (if (a:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (p:num)
        then 1
        else (p:num) - 1) ==
       1)
      ((num_mod:num->num->num->bool) (p:num)) [2]
  proof
    assume 2 * (r:num) + 1 = (p:num) [3];
    assume (num_coprime:num#num->bool) ((a:num),(p:num)) [4];
    assume (prime:num->bool) (p:num) [5];
    (r:num) = ((2 * (r:num) + 1) - 1) DIV 2 [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),5,4,3;
    (r:num) = ((p:num) - 1) DIV 2 [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXPAND_TAC "p"),5,4,3,6;
    ((a:num) EXP (r:num) ==
     (if (a:num) is_quadratic_residue
         (num_mod:num->num->num->bool) (p:num)
      then 1
      else (p:num) - 1))
    ((num_mod:num->num->num->bool) (p:num)) [8] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN (parse_term "r = (p - 1) DIV 2")
  (fun th -> ASM_SIMP_TAC [th; EULER_CRITERION])),5,4,3,7;
    ((((/\) :bool->bool->bool)
    (((((==) :num->num->(num->num->bool)->bool)
       ((((EXP) :num->num->num)
         ((((-) :num->num->num) (p :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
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
      ((((EXP) :num->num->num)
        ((((-) :num->num->num) (p :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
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
                  ((((*) :num->num->num) (a :num)) (x :num))) (p :num)))))
             (x :num)))))))))
     ((num_mod :num->num->num->bool) (p :num))))
    (((((==) :num->num->(num->num->bool)->bool)
      ((((EXP) :num->num->num) (a :num)) (r :num)))
     ((((COND :bool->num->num->num)
        ((((is_quadratic_residue) :num->(num->num->bool)->bool)
          (a :num)) ((num_mod :num->num->num->bool) (p :num))))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
      ((((-) :num->num->num) (p :num))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
    ((num_mod :num->num->num->bool) (p :num)))) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [CONG_REFL]),5,4,3,8;
    (((((==) :num->num->(num->num->bool)->bool)
       ((((*) :num->num->num)
         ((((EXP) :num->num->num)
           ((((-) :num->num->num) (p :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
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
                    (p :num))))) (x :num)))))))))
        ((((EXP) :num->num->num) (a :num)) (r :num))))
      ((((*) :num->num->num)
        ((((EXP) :num->num->num)
          ((((-) :num->num->num) (p :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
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
       ((((COND :bool->num->num->num)
          ((((is_quadratic_residue) :num->(num->num->bool)->bool)
            (a :num)) ((num_mod :num->num->num->bool) (p :num))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
        ((((-) :num->num->num) (p :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
     ((num_mod :num->num->num->bool) (p :num))) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CONG_MULT),5,4,3,9;
    !(x:num).
        (x:num) <= (r:num)
        ==> 1 <= (x:num)
        ==> (num_coprime:num#num->bool) ((p:num),(x:num)) [11]
    proof
      let x be num;
      assume (x:num) <= (r:num) [12];
      assume 1 <= (x:num) [13];
      0 < (x:num) /\ (x:num) < (p:num) [14]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,13,12;
      (prime:num->bool) (p:num) /\ 0 < (x:num) /\ (x:num) < (p:num) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,13,12,14;
      (num_coprime:num#num->bool) ((x:num),(p:num)) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRIME_COPRIME_LT),5,4,3,13,12,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),5,4,3,13,12,16;
    !(x:num).
        1 <= (x:num) /\ (x:num) <= (r:num)
        ==> (num_coprime:num#num->bool) ((p:num),(x:num)) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,11;
    (FINITE:(num->bool)->bool) (1..(r:num)) /\
    (!(x:num).
         (x:num) IN 1..(r:num)
         ==> (num_coprime:num#num->bool)
             ((p:num),(\(x:num). (x:num)) (x:num))) [18]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_NUMSEG; FINITE_NUMSEG])),5,4,3,17;
    (num_coprime:num#num->bool)
    ((p:num),
     (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
     (\(x:num). (x:num))) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC COPRIME_NPRODUCT),5,4,3,18;
    (num_coprime:num#num->bool)
    ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
     (\(x:num). (x:num)),
     (p:num)) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),5,4,3,19;
    (num_coprime:num#num->bool)
    ((nproduct:(num->bool)->(num->num)->num) (1..(r:num))
     (\(x:num). (x:num)),
     (p:num)) /\
    (1 *
     (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
     (\(x:num). (x:num)) ==
     (((p:num) - 1) EXP
      (CARD:(num->bool)->num)
      {(x:num) | (x:num) IN 1..(r:num) /\
                 (r:num) < ((a:num) * (x:num)) MOD (p:num)} *
      (a:num) EXP (r:num)) *
     (nproduct:(num->bool)->(num->num)->num) (1..(r:num))
     (\(x:num). (x:num)))
    ((num_mod:num->num->num->bool) (p:num)) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [MULT_CLAUSES; GSYM MULT_ASSOC; SIMP_RULE [GAUSS_LEMMA_1] GAUSS_LEMMA_2]),5,4,3,20;
    ?(a':num).
        (num_coprime:num#num->bool) ((a':num),(p:num)) /\
        (1 * (a':num) ==
         (((p:num) - 1) EXP
          (CARD:(num->bool)->num)
          {(x:num) | (x:num) IN 1..(r:num) /\
                     (r:num) < ((a:num) * (x:num)) MOD (p:num)} *
          (a:num) EXP (r:num)) *
         (a':num))
        ((num_mod:num->num->num->bool) (p:num)) [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "nproduct (1..r) (\\x. x)")),5,4,3,21;
    (1 ==
     ((p:num) - 1) EXP
     (CARD:(num->bool)->num)
     {(x:num) | (x:num) IN 1..(r:num) /\
                (r:num) < ((a:num) * (x:num)) MOD (p:num)} *
     (a:num) EXP (r:num))
    ((num_mod:num->num->num->bool) (p:num)) [23]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CONG_MULT_RCANCEL),5,4,3,22;
    ((((/\) :bool->bool->bool)
      (((((==) :num->num->(num->num->bool)->bool)
         ((((*) :num->num->num)
           ((((EXP) :num->num->num)
             ((((-) :num->num->num) (p :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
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
                      (p :num))))) (x :num)))))))))
          ((((EXP) :num->num->num) (a :num)) (r :num))))
        ((((*) :num->num->num)
          ((((EXP) :num->num->num)
            ((((-) :num->num->num) (p :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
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
                     (p :num))))) (x :num)))))))))
         ((((COND :bool->num->num->num)
            ((((is_quadratic_residue) :num->(num->num->bool)->bool)
              (a :num)) ((num_mod :num->num->num->bool) (p :num))))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((((-) :num->num->num) (p :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
       ((num_mod :num->num->num->bool) (p :num))))
     (((((==) :num->num->(num->num->bool)->bool)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
       ((((*) :num->num->num)
         ((((EXP) :num->num->num)
           ((((-) :num->num->num) (p :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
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
                    (p :num))))) (x :num)))))))))
        ((((EXP) :num->num->num) (a :num)) (r :num))))
      ((num_mod :num->num->num->bool) (p :num)))) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,10,23;
    ((((/\) :bool->bool->bool)
      (((((==) :num->num->(num->num->bool)->bool)
         ((((*) :num->num->num)
           ((((EXP) :num->num->num)
             ((((-) :num->num->num) (p :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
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
                      (p :num))))) (x :num)))))))))
          ((((COND :bool->num->num->num)
             ((((is_quadratic_residue) :num->(num->num->bool)->bool)
               (a :num)) ((num_mod :num->num->num->bool) (p :num))))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((((-) :num->num->num) (p :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
        ((((*) :num->num->num)
          ((((EXP) :num->num->num)
            ((((-) :num->num->num) (p :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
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
                     (p :num))))) (x :num)))))))))
         ((((EXP) :num->num->num) (a :num)) (r :num))))
       ((num_mod :num->num->num->bool) (p :num))))
     (((((==) :num->num->(num->num->bool)->bool)
        ((((*) :num->num->num)
          ((((EXP) :num->num->num)
            ((((-) :num->num->num) (p :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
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
                     (p :num))))) (x :num)))))))))
         ((((EXP) :num->num->num) (a :num)) (r :num))))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
      ((num_mod :num->num->num->bool) (p :num)))) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [CONG_SYM]),5,4,3,24;
    ?(y:num).
        (((p:num) - 1) EXP
         (CARD:(num->bool)->num)
         {(x:num) | (x:num) IN 1..(r:num) /\
                    (r:num) < ((a:num) * (x:num)) MOD (p:num)} *
         (if (a:num) is_quadratic_residue
             (num_mod:num->num->num->bool) (p:num)
          then 1
          else (p:num) - 1) ==
         (y:num))
        ((num_mod:num->num->num->bool) (p:num)) /\
        ((y:num) == 1) ((num_mod:num->num->num->bool) (p:num)) [26]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(p - 1) EXP CARD {x | x IN 1..r /\\ r < (a * x) MOD p} * a EXP r")),5,4,3,25;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CONG_TRANS),5,4,3,26;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let GAUSS_LEMMA_4 = Miz3_inline.prove
 (`prime p /\ coprime(a,p) /\ 2 * r + 1 = p
   ==> ((if EVEN(CARD{x | x IN 1..r /\ r < (a * x) MOD p}) then 1 else p - 1) *
        (if a is_quadratic_residue mod p then 1 else p - 1) == 1) (mod p)`,
  ("@binding:100/reciprocity.ml:530:4:GAUSS_LEMMA_4:0", {miz|parameter r a p be num;
(prime:num->bool) (p:num) /\
(num_coprime:num#num->bool) ((a:num),(p:num)) /\
2 * (r:num) + 1 = (p:num)
==> ((if (EVEN:num->bool)
         ((CARD:(num->bool)->num)
         {(x:num) | (x:num) IN 1..(r:num) /\
                    (r:num) < ((a:num) * (x:num)) MOD (p:num)})
      then 1
      else (p:num) - 1) *
     (if (a:num) is_quadratic_residue
         (num_mod:num->num->num->bool) (p:num)
      then 1
      else (p:num) - 1) ==
     1)
    ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  2 * (r:num) + 1 = (p:num)
  ==> (num_coprime:num#num->bool) ((a:num),(p:num))
  ==> (prime:num->bool) (p:num)
  ==> ((if (EVEN:num->bool)
           ((CARD:(num->bool)->num)
           {(x:num) | (x:num) IN 1..(r:num) /\
                      (r:num) < ((a:num) * (x:num)) MOD (p:num)})
        then 1
        else (p:num) - 1) *
       (if (a:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (p:num)
        then 1
        else (p:num) - 1) ==
       1)
      ((num_mod:num->num->num->bool) (p:num)) [2]
  proof
    assume 2 * (r:num) + 1 = (p:num) [3];
    assume (num_coprime:num#num->bool) ((a:num),(p:num)) [4];
    assume (prime:num->bool) (p:num) [5];
    (((((==) :num->num->(num->num->bool)->bool)
     ((((*) :num->num->num)
       ((((EXP) :num->num->num)
         ((((-) :num->num->num) (p :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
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
      ((((COND :bool->num->num->num)
         ((((is_quadratic_residue) :num->(num->num->bool)->bool)
           (a :num)) ((num_mod :num->num->num->bool) (p :num))))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
       ((((-) :num->num->num) (p :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
    ((((*) :num->num->num)
      ((((COND :bool->num->num->num)
         ((EVEN :num->bool)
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
                    (p :num))))) (x :num)))))))))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
       ((((-) :num->num->num) (p :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
     ((((COND :bool->num->num->num)
        ((((is_quadratic_residue) :num->(num->num->bool)->bool)
          (a :num)) ((num_mod :num->num->num->bool) (p :num))))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
      ((((-) :num->num->num) (p :num))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
    ((num_mod :num->num->num->bool) (p :num))) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [CONG_EXP_MINUS1; CONG_MULT; CONG_REFL; PRIME_GE_2]),5,4,3;
    (((((==) :num->num->(num->num->bool)->bool)
       ((((*) :num->num->num)
         ((((COND :bool->num->num->num)
            ((EVEN :num->bool)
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
                       (p :num))))) (x :num)))))))))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((((-) :num->num->num) (p :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((COND :bool->num->num->num)
           ((((is_quadratic_residue) :num->(num->num->bool)->bool)
             (a :num)) ((num_mod :num->num->num->bool) (p :num))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((((-) :num->num->num) (p :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
      ((((*) :num->num->num)
        ((((EXP) :num->num->num)
          ((((-) :num->num->num) (p :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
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
       ((((COND :bool->num->num->num)
          ((((is_quadratic_residue) :num->(num->num->bool)->bool)
            (a :num)) ((num_mod :num->num->num->bool) (p :num))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
        ((((-) :num->num->num) (p :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
     ((num_mod :num->num->num->bool) (p :num))) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [CONG_SYM]),5,4,3,6;
    ((((/\) :bool->bool->bool)
      (((((==) :num->num->(num->num->bool)->bool)
         ((((*) :num->num->num)
           ((((COND :bool->num->num->num)
              ((EVEN :num->bool)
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
                         (p :num))))) (x :num)))))))))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            ((((-) :num->num->num) (p :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((COND :bool->num->num->num)
             ((((is_quadratic_residue) :num->(num->num->bool)->bool)
               (a :num)) ((num_mod :num->num->num->bool) (p :num))))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((((-) :num->num->num) (p :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
        ((((*) :num->num->num)
          ((((EXP) :num->num->num)
            ((((-) :num->num->num) (p :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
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
                     (p :num))))) (x :num)))))))))
         ((((COND :bool->num->num->num)
            ((((is_quadratic_residue) :num->(num->num->bool)->bool)
              (a :num)) ((num_mod :num->num->num->bool) (p :num))))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((((-) :num->num->num) (p :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
       ((num_mod :num->num->num->bool) (p :num))))
     (((((==) :num->num->(num->num->bool)->bool)
        ((((*) :num->num->num)
          ((((EXP) :num->num->num)
            ((((-) :num->num->num) (p :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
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
                     (p :num))))) (x :num)))))))))
         ((((COND :bool->num->num->num)
            ((((is_quadratic_residue) :num->(num->num->bool)->bool)
              (a :num)) ((num_mod :num->num->num->bool) (p :num))))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((((-) :num->num->num) (p :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
      ((num_mod :num->num->num->bool) (p :num)))) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [GAUSS_LEMMA_3]),5,4,3,7;
    ?(y:num).
        ((if (EVEN:num->bool)
             ((CARD:(num->bool)->num)
             {(x:num) | (x:num) IN 1..(r:num) /\
                        (r:num) < ((a:num) * (x:num)) MOD (p:num)})
          then 1
          else (p:num) - 1) *
         (if (a:num) is_quadratic_residue
             (num_mod:num->num->num->bool) (p:num)
          then 1
          else (p:num) - 1) ==
         (y:num))
        ((num_mod:num->num->num->bool) (p:num)) /\
        ((y:num) == 1) ((num_mod:num->num->num->bool) (p:num)) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(p - 1) EXP CARD {x | x IN 1..r /\\ r < (a * x) MOD p} *\n              (if a is_quadratic_residue mod p then 1 else p - 1)")),5,4,3,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CONG_TRANS),5,4,3,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let GAUSS_LEMMA = Miz3_inline.prove
 (`!a p r. prime p /\ coprime(a,p) /\ 2 * r + 1 = p
           ==> (a is_quadratic_residue (mod p) <=>
                EVEN(CARD {x | x IN 1..r /\ r < (a * x) MOD p}))`,
  ("@binding:100/reciprocity.ml:540:4:GAUSS_LEMMA:0", {miz|!(a:num) (p:num) (r:num).
    (prime:num->bool) (p:num) /\
    (num_coprime:num#num->bool) ((a:num),(p:num)) /\
    2 * (r:num) + 1 = (p:num)
    ==> ((a:num) is_quadratic_residue
         (num_mod:num->num->num->bool) (p:num)) =
        (EVEN:num->bool)
        ((CARD:(num->bool)->num)
        {(x:num) | (x:num) IN 1..(r:num) /\
                   (r:num) < ((a:num) * (x:num)) MOD (p:num)}) [1]
proof
  !(r:num) (a:num) (p:num).
      (prime:num->bool) (p:num) /\
      (num_coprime:num#num->bool) ((a:num),(p:num)) /\
      2 * (r:num) + 1 = (p:num)
      ==> ((a:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (p:num)) =
          (EVEN:num->bool)
          ((CARD:(num->bool)->num)
          {(x:num) | (x:num) IN 1..(r:num) /\
                     (r:num) < ((a:num) * (x:num)) MOD (p:num)}) [2]
  proof
    let r a p be num;
    (prime:num->bool) (p:num) /\
    (num_coprime:num#num->bool) ((a:num),(p:num)) /\
    2 * (r:num) + 1 = (p:num)
    ==> ((a:num) is_quadratic_residue
         (num_mod:num->num->num->bool) (p:num)) =
        (EVEN:num->bool)
        ((CARD:(num->bool)->num)
        {(x:num) | (x:num) IN 1..(r:num) /\
                   (r:num) < ((a:num) * (x:num)) MOD (p:num)}) [3]
    proof
      assume (prime:num->bool) (p:num) /\
             (num_coprime:num#num->bool) ((a:num),(p:num)) /\
             2 * (r:num) + 1 = (p:num) [4];
      2 * (r:num) + 1 = (p:num)
      ==> (num_coprime:num#num->bool) ((a:num),(p:num))
      ==> (prime:num->bool) (p:num)
      ==> 3 <= (p:num) [5]
      proof
        assume 2 * (r:num) + 1 = (p:num) [6];
        assume (num_coprime:num#num->bool) ((a:num),(p:num)) [7];
        (r:num) = 0
        ==> (prime:num->bool) (2 * (r:num) + 1)
        ==> 3 <= 2 * (r:num) + 1 [8]
        proof
          assume (r:num) = 0 [9];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ASSUME (parse_term "r = 0"); ARITH; PRIME_1]),7,6,9;
        ~((r:num) = 0)
        ==> (prime:num->bool) (2 * (r:num) + 1)
        ==> 3 <= 2 * (r:num) + 1 [10]
        proof
          assume ~((r:num) = 0) [11];
          ~((r:num) = 0)
          ==> (prime:num->bool) (2 * (r:num) + 1)
          ==> 3 <= 2 * (r:num) + 1 [12]
            by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),7,6;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(r = 0)")),7,6,11,12;
        (prime:num->bool) (2 * (r:num) + 1) ==> 3 <= 2 * (r:num) + 1 [13]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "r = 0")),7,6,8,10;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (EXPAND_TAC "p"),7,6,13;
      3 <= (p:num) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),4,5;
      ~((a:num) is_quadratic_residue
        (num_mod:num->num->num->bool) (p:num))
      ==> (EVEN:num->bool)
          ((CARD:(num->bool)->num)
          {(x:num) | (x:num) IN 1..(r:num) /\
                     (r:num) < ((a:num) * (x:num)) MOD (p:num)})
      ==> (1 * ((p:num) - 1) == 1)
          ((num_mod:num->num->num->bool) (p:num))
      ==> ((p:num) - 1 == 1) ((num_mod:num->num->num->bool) (p:num)) [15]
      proof
        assume ~((a:num) is_quadratic_residue
                 (num_mod:num->num->num->bool) (p:num)) [16];
        assume (EVEN:num->bool)
               ((CARD:(num->bool)->num)
               {(x:num) | (x:num) IN 1..(r:num) /\
                          (r:num) < ((a:num) * (x:num)) MOD (p:num)}) [17];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [MULT_CLAUSES]),4,17,16;
      (a:num) is_quadratic_residue
      (num_mod:num->num->num->bool) (p:num)
      ==> ~(EVEN:num->bool)
           ((CARD:(num->bool)->num)
           {(x:num) | (x:num) IN 1..(r:num) /\
                      (r:num) < ((a:num) * (x:num)) MOD (p:num)})
      ==> (((p:num) - 1) * 1 == 1)
          ((num_mod:num->num->num->bool) (p:num))
      ==> (1 == (p:num) - 1) ((num_mod:num->num->num->bool) (p:num)) [18]
      proof
        assume (a:num) is_quadratic_residue
               (num_mod:num->num->num->bool) (p:num) [19];
        assume ~(EVEN:num->bool)
                ((CARD:(num->bool)->num)
                {(x:num) | (x:num) IN 1..(r:num) /\
                           (r:num) < ((a:num) * (x:num)) MOD (p:num)}) [20];
        ((p:num) - 1 == 1) ((num_mod:num->num->num->bool) (p:num))
        ==> (1 == (p:num) - 1) ((num_mod:num->num->num->bool) (p:num)) [21]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [CONG_SYM]),4,20,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES]),4,20,19,21;
      ((((==>) :bool->bool->bool)
        (((((==) :num->num->(num->num->bool)->bool)
           ((((*) :num->num->num)
             ((((COND :bool->num->num->num)
                ((EVEN :num->bool)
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
                           (p :num))))) (x :num)))))))))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((((-) :num->num->num) (p :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((COND :bool->num->num->num)
               ((((is_quadratic_residue) :num->(num->num->bool)->bool)
                 (a :num)) ((num_mod :num->num->num->bool) (p :num))))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             ((((-) :num->num->num) (p :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((num_mod :num->num->num->bool) (p :num))))
       (((((==) :num->num->(num->num->bool)->bool)
          ((((COND :bool->num->num->num)
             ((((is_quadratic_residue) :num->(num->num->bool)->bool)
               (a :num)) ((num_mod :num->num->num->bool) (p :num))))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((((-) :num->num->num) (p :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((COND :bool->num->num->num)
            ((EVEN :num->bool)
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
                       (p :num))))) (x :num)))))))))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          ((((-) :num->num->num) (p :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((num_mod :num->num->num->bool) (p :num)))) [22]
        by MIZ3_HOL_BRANCHES [""] 2 (REPEAT (then_ COND_CASES_TAC (ASM_SIMP_TAC [CONG_REFL]))),4,15,18;
      ((if (a:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (p:num)
        then 1
        else (p:num) - 1) ==
       (if (EVEN:num->bool)
           ((CARD:(num->bool)->num)
           {(x:num) | (x:num) IN 1..(r:num) /\
                      (r:num) < ((a:num) * (x:num)) MOD (p:num)})
        then 1
        else (p:num) - 1))
      ((num_mod:num->num->num->bool) (p:num)) [23]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP GAUSS_LEMMA_4))),4,22;
      3 <= (p:num) /\
      ((if (a:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (p:num)
        then 1
        else (p:num) - 1) ==
       (if (EVEN:num->bool)
           ((CARD:(num->bool)->num)
           {(x:num) | (x:num) IN 1..(r:num) /\
                      (r:num) < ((a:num) * (x:num)) MOD (p:num)})
        then 1
        else (p:num) - 1))
      ((num_mod:num->num->num->bool) (p:num)) [24]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,14,23;
      ?(p':num).
          3 <= (p':num) /\
          ((if (a:num) is_quadratic_residue
               (num_mod:num->num->num->bool) (p:num)
            then 1
            else (p':num) - 1) ==
           (if (EVEN:num->bool)
               ((CARD:(num->bool)->num)
               {(x:num) | (x:num) IN 1..(r:num) /\
                          (r:num) < ((a:num) * (x:num)) MOD (p:num)})
            then 1
            else (p':num) - 1))
          ((num_mod:num->num->num->bool) (p':num)) [25]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "p:num")),4,24;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC CONG_COND_LEMMA),4,25;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A more symmetrical version.                                               *)
(* ------------------------------------------------------------------------- *)

let GAUSS_LEMMA_SYM = Miz3_inline.prove
 (`!p q r s. prime p /\ prime q /\ coprime(p,q) /\
             2 * r + 1 = p /\ 2 * s + 1 = q
             ==> (q is_quadratic_residue (mod p) <=>
                  EVEN(CARD {x,y | x IN 1..r /\ y IN 1..s /\
                                   q * x < p * y /\ p * y <= q * x + r}))`,
  ("@binding:100/reciprocity.ml:558:4:GAUSS_LEMMA_SYM:0", {miz|!(p:num) (q:num) (r:num) (s:num).
    (prime:num->bool) (p:num) /\
    (prime:num->bool) (q:num) /\
    (num_coprime:num#num->bool) ((p:num),(q:num)) /\
    2 * (r:num) + 1 = (p:num) /\
    2 * (s:num) + 1 = (q:num)
    ==> ((q:num) is_quadratic_residue
         (num_mod:num->num->num->bool) (p:num)) =
        (EVEN:num->bool)
        ((CARD:(num#num->bool)->num)
        {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                           (y:num) IN 1..(s:num) /\
                           (q:num) * (x:num) < (p:num) * (y:num) /\
                           (p:num) * (y:num) <=
                           (q:num) * (x:num) + (r:num)}) [1]
proof
  !(s:num) (p:num) (q:num) (r:num).
      2 * (s:num) + 1 = (q:num)
      ==> 2 * (r:num) + 1 = (p:num)
      ==> (num_coprime:num#num->bool) ((q:num),(p:num))
      ==> (prime:num->bool) (q:num)
      ==> (prime:num->bool) (p:num)
      ==> ((q:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (p:num)) =
          (EVEN:num->bool)
          ((CARD:(num#num->bool)->num)
          {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (q:num) * (x:num) < (p:num) * (y:num) /\
                             (p:num) * (y:num) <=
                             (q:num) * (x:num) + (r:num)}) [2]
  proof
    let s p q r be num;
    assume 2 * (s:num) + 1 = (q:num) [3];
    assume 2 * (r:num) + 1 = (p:num) [4];
    assume (num_coprime:num#num->bool) ((q:num),(p:num)) [5];
    assume (prime:num->bool) (q:num) [6];
    assume (prime:num->bool) (p:num) [7];
    !(x:num).
        (1 <= (x:num) /\ (x:num) <= (r:num)) /\
        (r:num) < ((q:num) * (x:num)) MOD (p:num)
        ==> ((q:num) * (x:num)) DIV (p:num) + 1 <= (s:num) [8]
    proof
      let x be num;
      (r:num) < ((q:num) * (x:num)) MOD (p:num)
      ==> (x:num) <= (r:num)
      ==> 1 <= (x:num)
      ==> ((q:num) * (x:num)) DIV (p:num) + 1 <= (s:num) [9]
      proof
        assume (r:num) < ((q:num) * (x:num)) MOD (p:num) [10];
        assume (x:num) <= (r:num) [11];
        assume 1 <= (x:num) [12];
        ((q:num) * (x:num)) DIV (p:num) * (p:num) + (r:num) <
        (q:num) * (x:num) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_IMP_NZ; LT_ADD_LCANCEL; DIVISION]),7,6,5,4,3,12,11,10;
        (p:num) * ((q:num) * (x:num)) DIV (p:num) + (r:num) <
        (q:num) * (x:num) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [MULT_SYM]),7,6,5,4,3,12,11,10,13;
        (p:num) * ((q:num) * (x:num)) DIV (p:num) + (r:num) <
        (q:num) * (x:num) /\
        (q:num) * (x:num) <= (q:num) * (r:num) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_MULT_LCANCEL]),7,6,5,4,3,12,11,10,14;
        ?(n:num).
            (p:num) * ((q:num) * (x:num)) DIV (p:num) + (r:num) <
            (n:num) /\
            (n:num) <= (q:num) * (r:num) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "q * x")),7,6,5,4,3,12,11,10,15;
        (p:num) * ((q:num) * (x:num)) DIV (p:num) + (r:num) <
        (q:num) * (r:num) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LTE_TRANS),7,6,5,4,3,12,11,10,16;
        (2 * (r:num)) *
        ((2 * (s:num) + 1) * (x:num)) DIV (2 * (r:num) + 1) <
        (2 * (r:num)) * (s:num)
        ==> ((2 * (s:num) + 1) * (x:num)) DIV (2 * (r:num) + 1) + 1 <=
            (s:num) [18]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [LT_MULT_LCANCEL; ARITH_RULE (parse_term "x < y ==> x + 1 <= y")]),7,6,5,4,3,12,11,10;
        (2 * (r:num) + 1) *
        ((2 * (s:num) + 1) * (x:num)) DIV (2 * (r:num) + 1) +
        (r:num) <
        (2 * (s:num) + 1) * (r:num)
        ==> ((2 * (s:num) + 1) * (x:num)) DIV (2 * (r:num) + 1) + 1 <=
            (s:num) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (ARITH_RULE
           (parse_term
              "(2 * r + 1) * d + r < (2 * s + 1) * r\n                    ==> (2 * r) * d < (2 * r) * s"))))),7,6,5,4,3,12,11,10,18;
        (p:num) * ((q:num) * (x:num)) DIV (p:num) + (r:num) <
        (q:num) * (r:num)
        ==> ((q:num) * (x:num)) DIV (p:num) + 1 <= (s:num) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["p"; "q"]),7,6,5,4,3,12,11,10,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p * (q * x) DIV p + r < q * r") MP_TAC),7,6,5,4,3,12,11,10,17,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,3,9;
    (FINITE:(num->bool)->bool) (1..(r:num)) /\
    (FINITE:(num->bool)->bool) (1..(s:num)) /\
    (!(x:num).
         (x:num) IN 1..(r:num) /\
         (r:num) < ((q:num) * (x:num)) MOD (p:num)
         ==> ((q:num) * (x:num)) DIV (p:num) + 1 IN 1..(s:num)) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG; ARITH_RULE (parse_term "1 <= x + 1")]),7,6,5,4,3,8;
    (CARD:(num#num->bool)->num)
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (y:num) = ((q:num) * (x:num)) DIV (p:num) + 1 /\
                       (r:num) < ((q:num) * (x:num)) MOD (p:num)} =
    (CARD:(num->bool)->num)
    {(x:num) | (x:num) IN 1..(r:num) /\
               (r:num) < ((q:num) * (x:num)) MOD (p:num)} [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBCROSS_DETERMINATE),7,6,5,4,3,21;
    (CARD:(num->bool)->num)
    {(x:num) | (x:num) IN 1..(r:num) /\
               (r:num) < ((q:num) * (x:num)) MOD (p:num)} =
    (CARD:(num#num->bool)->num)
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (y:num) = ((q:num) * (x:num)) DIV (p:num) + 1 /\
                       (r:num) < ((q:num) * (x:num)) MOD (p:num)} [23]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),7,6,5,4,3,22;
    !(y:num) (x:num).
        ((x:num) IN 1..(r:num) /\
         (y:num) IN 1..(s:num) /\
         (y:num) = ((q:num) * (x:num)) DIV (p:num) + 1 /\
         (r:num) < ((q:num) * (x:num)) MOD (p:num)) =
        ((x:num) IN 1..(r:num) /\
         (y:num) IN 1..(s:num) /\
         (q:num) * (x:num) < (p:num) * (y:num) /\
         (p:num) * (y:num) <= (q:num) * (x:num) + (r:num)) [24]
    proof
      let y x be num;
      (y:num) = ((q:num) * (x:num)) DIV (p:num) + 1 /\
      (r:num) < ((q:num) * (x:num)) MOD (p:num)
      ==> (q:num) * (x:num) < (p:num) * (y:num) /\
          (p:num) * (y:num) <= (q:num) * (x:num) + (r:num) [25]
      proof
        assume (y:num) = ((q:num) * (x:num)) DIV (p:num) + 1 /\
               (r:num) < ((q:num) * (x:num)) MOD (p:num) [26];
        2 * (r:num) + 1 = (p:num)
        ==> (r:num) < ((q:num) * (x:num)) MOD (p:num)
        ==> (q:num) * (x:num) =
            ((q:num) * (x:num)) DIV (p:num) * (p:num) +
            ((q:num) * (x:num)) MOD (p:num) /\
            ((q:num) * (x:num)) MOD (p:num) < (p:num)
        ==> (q:num) * (x:num) <
            (p:num) * (((q:num) * (x:num)) DIV (p:num) + 1) /\
            (p:num) * (((q:num) * (x:num)) DIV (p:num) + 1) <=
            (q:num) * (x:num) + (r:num) [27]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),7,6,5,3,26;
        (r:num) < ((q:num) * (x:num)) MOD (p:num)
        ==> (q:num) * (x:num) =
            ((q:num) * (x:num)) DIV (p:num) * (p:num) +
            ((q:num) * (x:num)) MOD (p:num) /\
            ((q:num) * (x:num)) MOD (p:num) < (p:num)
        ==> (q:num) * (x:num) <
            (p:num) * (((q:num) * (x:num)) DIV (p:num) + 1) /\
            (p:num) * (((q:num) * (x:num)) DIV (p:num) + 1) <=
            (q:num) * (x:num) + (r:num) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "2 * r + 1 = p")),7,6,5,4,3,26,27;
        (q:num) * (x:num) =
        ((q:num) * (x:num)) DIV (p:num) * (p:num) +
        ((q:num) * (x:num)) MOD (p:num) /\
        ((q:num) * (x:num)) MOD (p:num) < (p:num)
        ==> (q:num) * (x:num) < (p:num) * (y:num) /\
            (p:num) * (y:num) <= (q:num) * (x:num) + (r:num) [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)),7,6,5,4,3,26,28;
        ~((p:num) = 0)
        ==> (q:num) * (x:num) < (p:num) * (y:num) /\
            (p:num) * (y:num) <= (q:num) * (x:num) + (r:num) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "q * x"))) (MATCH_MP DIVISION))),7,6,5,4,3,26,29;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (MATCH_MP PRIME_IMP_NZ (ASSUME (parse_term "prime p")))),7,6,5,4,3,26,30;
      (q:num) * (x:num) < (p:num) * (y:num) /\
      (p:num) * (y:num) <= (q:num) * (x:num) + (r:num)
      ==> (y:num) = ((q:num) * (x:num)) DIV (p:num) + 1 /\
          (r:num) < ((q:num) * (x:num)) MOD (p:num) [31]
      proof
        assume (q:num) * (x:num) < (p:num) * (y:num) /\
               (p:num) * (y:num) <= (q:num) * (x:num) + (r:num) [32];
        (y:num) <= ((q:num) * (x:num)) DIV (p:num) ==> (F:bool) [33]
        proof
          assume (y:num) <= ((q:num) * (x:num)) DIV (p:num) [34];
          (y:num) * (p:num) <=
          ((q:num) * (x:num)) DIV (p:num) * (p:num) [35]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LE_MULT_RCANCEL; PRIME_IMP_NZ]),7,6,5,4,3,32,34;
          (q:num) * (x:num) =
          ((q:num) * (x:num)) DIV (p:num) * (p:num) +
          ((q:num) * (x:num)) MOD (p:num) /\
          ((q:num) * (x:num)) MOD (p:num) < (p:num)
          ==> (y:num) * (p:num) <=
              ((q:num) * (x:num)) DIV (p:num) * (p:num)
          ==> (F:bool) [36]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,6,5,4,3,32,34;
          ~((p:num) = 0)
          ==> (y:num) * (p:num) <=
              ((q:num) * (x:num)) DIV (p:num) * (p:num)
          ==> (F:bool) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "q * x"))) (MATCH_MP DIVISION))),7,6,5,4,3,32,34,36;
          (y:num) * (p:num) <=
          ((q:num) * (x:num)) DIV (p:num) * (p:num)
          ==> (F:bool) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (MATCH_MP PRIME_IMP_NZ (ASSUME (parse_term "prime p")))),7,6,5,4,3,32,34,37;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "y * p <= ((q * x) DIV p) * p") MP_TAC),7,6,5,4,3,32,34,35,38;
        ((q:num) * (x:num)) DIV (p:num) + 2 <= (y:num) ==> (F:bool) [39]
        proof
          assume ((q:num) * (x:num)) DIV (p:num) + 2 <= (y:num) [40];
          (((q:num) * (x:num)) DIV (p:num) + 2) * (p:num) <=
          (y:num) * (p:num) [41]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LE_MULT_RCANCEL; PRIME_IMP_NZ]),7,6,5,4,3,32,40;
          (q:num) * (x:num) =
          ((q:num) * (x:num)) DIV (p:num) * (p:num) +
          ((q:num) * (x:num)) MOD (p:num) /\
          ((q:num) * (x:num)) MOD (p:num) < (p:num)
          ==> (((q:num) * (x:num)) DIV (p:num) + 2) * (p:num) <=
              (y:num) * (p:num)
          ==> (F:bool) [42]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,6,5,4,3,32,40;
          ~((p:num) = 0)
          ==> (((q:num) * (x:num)) DIV (p:num) + 2) * (p:num) <=
              (y:num) * (p:num)
          ==> (F:bool) [43]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "q * x"))) (MATCH_MP DIVISION))),7,6,5,4,3,32,40,42;
          (((q:num) * (x:num)) DIV (p:num) + 2) * (p:num) <=
          (y:num) * (p:num)
          ==> (F:bool) [44]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (MATCH_MP PRIME_IMP_NZ (ASSUME (parse_term "prime p")))),7,6,5,4,3,32,40,43;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "((q * x) DIV p + 2) * p <= y * p") MP_TAC),7,6,5,4,3,32,40,41,44;
        ~((y:num) <= ((q:num) * (x:num)) DIV (p:num)) /\
        ~(((q:num) * (x:num)) DIV (p:num) + 2 <= (y:num)) [45]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),7,6,5,4,3,32,33,39;
        (y:num) = ((q:num) * (x:num)) DIV (p:num) + 1 [46]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "~(x <= y) /\\ ~(y + 2 <= x) ==> x = y + 1"))),7,6,5,4,3,32,45;
        (q:num) * (x:num) <
        (p:num) * (((q:num) * (x:num)) DIV (p:num) + 1) /\
        (p:num) * (((q:num) * (x:num)) DIV (p:num) + 1) <=
        (q:num) * (x:num) + (r:num)
        ==> (r:num) < ((q:num) * (x:num)) MOD (p:num) [47]
        proof
          assume (q:num) * (x:num) <
                 (p:num) * (((q:num) * (x:num)) DIV (p:num) + 1) /\
                 (p:num) * (((q:num) * (x:num)) DIV (p:num) + 1) <=
                 (q:num) * (x:num) + (r:num) [48];
          2 * (r:num) + 1 = (p:num) /\
          (p:num) * (((q:num) * (x:num)) DIV (p:num) + 1) <=
          (((q:num) * (x:num)) DIV (p:num) * (p:num) +
           ((q:num) * (x:num)) MOD (p:num)) +
          (r:num) [49]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVISION; PRIME_IMP_NZ]),7,6,5,4,3,48;
          ?(p':num) (d:num).
              2 * (r:num) + 1 = (p':num) /\
              (p':num) * ((d:num) + 1) <=
              ((d:num) * (p':num) + ((q:num) * (x:num)) MOD (p:num)) +
              (r:num) [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "p:num"; parse_term "(q * x) DIV p"]),7,6,5,4,3,48,49;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term
        "!p d. 2 * r + 1 = p /\\ p * (d + 1) <= (d * p + m) + r ==> r < m"))),7,6,5,4,3,48,50;
        (y:num) = ((q:num) * (x:num)) DIV (p:num) + 1
        ==> (r:num) < ((q:num) * (x:num)) MOD (p:num) [51]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),7,6,5,4,3,32,47;
        (y:num) = ((q:num) * (x:num)) DIV (p:num) + 1 /\
        ((y:num) = ((q:num) * (x:num)) DIV (p:num) + 1
         ==> (r:num) < ((q:num) * (x:num)) MOD (p:num)) [52]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,3,32,46,51;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))),7,6,5,4,3,32,52;
      ((y:num) = ((q:num) * (x:num)) DIV (p:num) + 1 /\
       (r:num) < ((q:num) * (x:num)) MOD (p:num)) =
      ((q:num) * (x:num) < (p:num) * (y:num) /\
       (p:num) * (y:num) <= (q:num) * (x:num) + (r:num)) [53]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (EQ_TAC),7,6,5,4,3,25,31;
      ((y:num) IN 1..(s:num) /\
       (y:num) = ((q:num) * (x:num)) DIV (p:num) + 1 /\
       (r:num) < ((q:num) * (x:num)) MOD (p:num)) =
      ((y:num) IN 1..(s:num) /\
       (q:num) * (x:num) < (p:num) * (y:num) /\
       (p:num) * (y:num) <= (q:num) * (x:num) + (r:num)) [54]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,5,4,3,53;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,5,4,3,54;
    !(p1:num) (p2:num).
        ((p1:num) IN 1..(r:num) /\
         (p2:num) IN 1..(s:num) /\
         (p2:num) = ((q:num) * (p1:num)) DIV (p:num) + 1 /\
         (r:num) < ((q:num) * (p1:num)) MOD (p:num)) =
        ((p1:num) IN 1..(r:num) /\
         (p2:num) IN 1..(s:num) /\
         (q:num) * (p1:num) < (p:num) * (p2:num) /\
         (p:num) * (p2:num) <= (q:num) * (p1:num) + (r:num)) [55]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "y:num"]),7,6,5,4,3,24;
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (y:num) = ((q:num) * (x:num)) DIV (p:num) + 1 /\
                       (r:num) < ((q:num) * (x:num)) MOD (p:num)} =
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (q:num) * (x:num) < (p:num) * (y:num) /\
                       (p:num) * (y:num) <= (q:num) * (x:num) + (r:num)} [56]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_PAIR_THM; FORALL_PAIR_THM]),7,6,5,4,3,55;
    (CARD:(num#num->bool)->num)
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (y:num) = ((q:num) * (x:num)) DIV (p:num) + 1 /\
                       (r:num) < ((q:num) * (x:num)) MOD (p:num)} =
    (CARD:(num#num->bool)->num)
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (q:num) * (x:num) < (p:num) * (y:num) /\
                       (p:num) * (y:num) <= (q:num) * (x:num) + (r:num)} [57]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,5,4,3,56;
    ((((/\) :bool->bool->bool)
    ((((=) :num->num->bool)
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
                 ((((*) :num->num->num) (q :num)) (x :num))) (p :num)))))
            (x :num))))))))
     ((CARD :(num#num->bool)->num)
      ((GSPEC :(num#num->bool)->num#num->bool)
       (\(v :num#num).
        (((?) :(num->bool)->bool)
         (\(x :num).
          (((?) :(num->bool)->bool)
           (\(y :num).
            ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
              ((((/\) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (r :num))))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (y :num))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (s :num))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool) (y :num))
                   ((((+) :num->num->num)
                     ((((DIV) :num->num->num)
                       ((((*) :num->num->num) (q :num)) (x :num)))
                      (p :num)))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((<) :num->num->bool) (r :num))
                  ((((MOD) :num->num->num)
                    ((((*) :num->num->num) (q :num)) (x :num)))
                   (p :num)))))))
             ((((,) :num->num->num#num) (x :num)) (y :num))))))))))))
    ((((=) :num->num->bool)
     ((CARD :(num#num->bool)->num)
      ((GSPEC :(num#num->bool)->num#num->bool)
       (\(v :num#num).
        (((?) :(num->bool)->bool)
         (\(x :num).
          (((?) :(num->bool)->bool)
           (\(y :num).
            ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
              ((((/\) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (r :num))))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (y :num))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (s :num))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool) (y :num))
                   ((((+) :num->num->num)
                     ((((DIV) :num->num->num)
                       ((((*) :num->num->num) (q :num)) (x :num)))
                      (p :num)))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((<) :num->num->bool) (r :num))
                  ((((MOD) :num->num->num)
                    ((((*) :num->num->num) (q :num)) (x :num)))
                   (p :num)))))))
             ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
    ((CARD :(num#num->bool)->num)
     ((GSPEC :(num#num->bool)->num#num->bool)
      (\(v :num#num).
       (((?) :(num->bool)->bool)
        (\(x :num).
         (((?) :(num->bool)->bool)
          (\(y :num).
           ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
             ((((/\) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (r :num))))
              ((((/\) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (y :num))
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (s :num))))
               ((((/\) :bool->bool->bool)
                 ((((<) :num->num->bool)
                   ((((*) :num->num->num) (q :num)) (x :num)))
                  ((((*) :num->num->num) (p :num)) (y :num))))
                ((((<=) :num->num->bool)
                  ((((*) :num->num->num) (p :num)) (y :num)))
                 ((((+) :num->num->num)
                   ((((*) :num->num->num) (q :num)) (x :num)))
                  (r :num)))))))
            ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))) [58]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,3,23,57;
    ?(y:num).
        (CARD:(num->bool)->num)
        {(x:num) | (x:num) IN 1..(r:num) /\
                   (r:num) < ((q:num) * (x:num)) MOD (p:num)} =
        (y:num) /\
        (y:num) =
        (CARD:(num#num->bool)->num)
        {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                           (y:num) IN 1..(s:num) /\
                           (q:num) * (x:num) < (p:num) * (y:num) /\
                           (p:num) * (y:num) <=
                           (q:num) * (x:num) + (r:num)} [59]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "CARD {x,y | x IN 1..r /\\ y IN 1..s /\\\n                y = (q * x) DIV p + 1 /\\ r < (q * x) MOD p}")),7,6,5,4,3,58;
    (CARD:(num->bool)->num)
    {(x:num) | (x:num) IN 1..(r:num) /\
               (r:num) < ((q:num) * (x:num)) MOD (p:num)} =
    (CARD:(num#num->bool)->num)
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (q:num) * (x:num) < (p:num) * (y:num) /\
                       (p:num) * (y:num) <= (q:num) * (x:num) + (r:num)} [60]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),7,6,5,4,3,59;
    (EVEN:num->bool)
    ((CARD:(num->bool)->num)
    {(x:num) | (x:num) IN 1..(r:num) /\
               (r:num) < ((q:num) * (x:num)) MOD (p:num)}) =
    (EVEN:num->bool)
    ((CARD:(num#num->bool)->num)
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (q:num) * (x:num) < (p:num) * (y:num) /\
                       (p:num) * (y:num) <= (q:num) * (x:num) + (r:num)}) [61]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,5,4,3,60;
    ((((==>) :bool->bool->bool)
      ((((=) :bool->bool->bool)
        ((((is_quadratic_residue) :num->(num->num->bool)->bool)
          (q :num)) ((num_mod :num->num->num->bool) (p :num))))
       ((EVEN :num->bool)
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
                   ((((*) :num->num->num) (q :num)) (x :num)))
                  (p :num))))) (x :num))))))))))
     ((((=) :bool->bool->bool)
       ((EVEN :num->bool)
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
                   ((((*) :num->num->num) (q :num)) (x :num)))
                  (p :num))))) (x :num)))))))))
      ((EVEN :num->bool)
       ((CARD :(num#num->bool)->num)
        ((GSPEC :(num#num->bool)->num#num->bool)
         (\(v :num#num).
          (((?) :(num->bool)->bool)
           (\(x :num).
            (((?) :(num->bool)->bool)
             (\(y :num).
              ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (r :num))))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (y :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (s :num))))
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool)
                      ((((*) :num->num->num) (q :num)) (x :num)))
                     ((((*) :num->num->num) (p :num)) (y :num))))
                   ((((<=) :num->num->bool)
                     ((((*) :num->num->num) (p :num)) (y :num)))
                    ((((+) :num->num->num)
                      ((((*) :num->num->num) (q :num)) (x :num)))
                     (r :num)))))))
               ((((,) :num->num->num#num) (x :num)) (y :num))))))))))))) [62]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),7,6,5,4,3,61;
    ((prime:num->bool) (p:num) /\
     (num_coprime:num#num->bool) ((q:num),(p:num)) /\
     2 * (r:num) + 1 = (p:num)
     ==> ((q:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (p:num)) =
         (EVEN:num->bool)
         ((CARD:(num->bool)->num)
         {(x:num) | (x:num) IN 1..(r:num) /\
                    (r:num) < ((q:num) * (x:num)) MOD (p:num)}))
    ==> ((q:num) is_quadratic_residue
         (num_mod:num->num->num->bool) (p:num)) =
        (EVEN:num->bool)
        ((CARD:(num#num->bool)->num)
        {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                           (y:num) IN 1..(s:num) /\
                           (q:num) * (x:num) < (p:num) * (y:num) /\
                           (p:num) * (y:num) <=
                           (q:num) * (x:num) + (r:num)}) [63]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),7,6,5,4,3,62;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "q:num"; parse_term "p:num"; parse_term "r:num"]
     GAUSS_LEMMA)),7,6,5,4,3,63;
  !(p:num) (q:num) (r:num) (s:num).
      (prime:num->bool) (p:num) /\
      (prime:num->bool) (q:num) /\
      (num_coprime:num#num->bool) ((q:num),(p:num)) /\
      2 * (r:num) + 1 = (p:num) /\
      2 * (s:num) + 1 = (q:num)
      ==> ((q:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (p:num)) =
          (EVEN:num->bool)
          ((CARD:(num#num->bool)->num)
          {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (q:num) * (x:num) < (p:num) * (y:num) /\
                             (p:num) * (y:num) <=
                             (q:num) * (x:num) + (r:num)}) [64]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),64;
|miz}));;

let GAUSS_LEMMA_SYM' = Miz3_inline.prove
 (`!p q r s. prime p /\ prime q /\ coprime(p,q) /\
             2 * r + 1 = p /\ 2 * s + 1 = q
             ==> (p is_quadratic_residue (mod q) <=>
                  EVEN(CARD {x,y | x IN 1..r /\ y IN 1..s /\
                                   p * y < q * x /\ q * x <= p * y + s}))`,
  ("@binding:100/reciprocity.ml:608:4:GAUSS_LEMMA_SYM':0", {miz|!(p:num) (q:num) (r:num) (s:num).
    (prime:num->bool) (p:num) /\
    (prime:num->bool) (q:num) /\
    (num_coprime:num#num->bool) ((p:num),(q:num)) /\
    2 * (r:num) + 1 = (p:num) /\
    2 * (s:num) + 1 = (q:num)
    ==> ((p:num) is_quadratic_residue
         (num_mod:num->num->num->bool) (q:num)) =
        (EVEN:num->bool)
        ((CARD:(num#num->bool)->num)
        {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                           (y:num) IN 1..(s:num) /\
                           (p:num) * (y:num) < (q:num) * (x:num) /\
                           (q:num) * (x:num) <=
                           (p:num) * (y:num) + (s:num)}) [1]
proof
  !(r:num) (q:num) (p:num) (s:num).
      2 * (s:num) + 1 = (q:num)
      ==> 2 * (r:num) + 1 = (p:num)
      ==> (num_coprime:num#num->bool) ((p:num),(q:num))
      ==> (prime:num->bool) (q:num)
      ==> (prime:num->bool) (p:num)
      ==> ((p:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (q:num)) =
          (EVEN:num->bool)
          ((CARD:(num#num->bool)->num)
          {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                             (y:num) IN 1..(s:num) /\
                             (p:num) * (y:num) < (q:num) * (x:num) /\
                             (q:num) * (x:num) <=
                             (p:num) * (y:num) + (s:num)}) [2]
  proof
    let r q p s be num;
    assume 2 * (s:num) + 1 = (q:num) [3];
    assume 2 * (r:num) + 1 = (p:num) [4];
    assume (num_coprime:num#num->bool) ((p:num),(q:num)) [5];
    assume (prime:num->bool) (q:num) [6];
    assume (prime:num->bool) (p:num) [7];
    {(y:num),(y':num) | (y:num) IN 1..(r:num) /\
                        (y':num) IN 1..(s:num) /\
                        (p:num) * (y':num) < (q:num) * (y:num) /\
                        (q:num) * (y:num) <=
                        (p:num) * (y':num) + (s:num)} =
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (p:num) * (y:num) < (q:num) * (x:num) /\
                       (q:num) * (x:num) <= (p:num) * (y:num) + (s:num)} [8]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [EXTENSION; FORALL_PAIR_THM]),7,6,5,4,3;
    (CARD:(num#num->bool)->num)
    {(y:num),(y':num) | (y:num) IN 1..(r:num) /\
                        (y':num) IN 1..(s:num) /\
                        (p:num) * (y':num) < (q:num) * (y:num) /\
                        (q:num) * (y:num) <=
                        (p:num) * (y':num) + (s:num)} =
    (CARD:(num#num->bool)->num)
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (p:num) * (y:num) < (q:num) * (x:num) /\
                       (q:num) * (x:num) <= (p:num) * (y:num) + (s:num)} [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,5,4,3,8;
    (CARD:(num#num->bool)->num)
    {(x:num),(y:num) | (x:num) IN 1..(s:num) /\
                       (y:num) IN 1..(r:num) /\
                       (p:num) * (x:num) < (q:num) * (y:num) /\
                       (q:num) * (y:num) <= (p:num) * (x:num) + (s:num)} =
    (CARD:(num#num->bool)->num)
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (p:num) * (y:num) < (q:num) * (x:num) /\
                       (q:num) * (x:num) <= (p:num) * (y:num) + (s:num)} [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [CARD_SUBCROSS_SWAP]),7,6,5,4,3,9;
    (EVEN:num->bool)
    ((CARD:(num#num->bool)->num)
    {(x:num),(y:num) | (x:num) IN 1..(s:num) /\
                       (y:num) IN 1..(r:num) /\
                       (p:num) * (x:num) < (q:num) * (y:num) /\
                       (q:num) * (y:num) <= (p:num) * (x:num) + (s:num)}) =
    (EVEN:num->bool)
    ((CARD:(num#num->bool)->num)
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (p:num) * (y:num) < (q:num) * (x:num) /\
                       (q:num) * (x:num) <= (p:num) * (y:num) + (s:num)}) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,5,4,3,10;
    ((p:num) is_quadratic_residue
     (num_mod:num->num->num->bool) (q:num)) =
    (EVEN:num->bool)
    ((CARD:(num#num->bool)->num)
    {(x:num),(y:num) | (x:num) IN 1..(s:num) /\
                       (y:num) IN 1..(r:num) /\
                       (p:num) * (x:num) < (q:num) * (y:num) /\
                       (q:num) * (y:num) <= (p:num) * (x:num) + (s:num)})
    ==> ((p:num) is_quadratic_residue
         (num_mod:num->num->num->bool) (q:num)) =
        (EVEN:num->bool)
        ((CARD:(num#num->bool)->num)
        {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                           (y:num) IN 1..(s:num) /\
                           (p:num) * (y:num) < (q:num) * (x:num) /\
                           (q:num) * (x:num) <=
                           (p:num) * (y:num) + (s:num)}) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),7,6,5,4,3,11;
    ((prime:num->bool) (q:num) /\
     (prime:num->bool) (p:num) /\
     (num_coprime:num#num->bool) ((p:num),(q:num)) /\
     2 * (s:num) + 1 = (q:num) /\
     2 * (r:num) + 1 = (p:num)
     ==> ((p:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (q:num)) =
         (EVEN:num->bool)
         ((CARD:(num#num->bool)->num)
         {(x:num),(y:num) | (x:num) IN 1..(s:num) /\
                            (y:num) IN 1..(r:num) /\
                            (p:num) * (x:num) < (q:num) * (y:num) /\
                            (q:num) * (y:num) <=
                            (p:num) * (x:num) + (s:num)}))
    ==> ((p:num) is_quadratic_residue
         (num_mod:num->num->num->bool) (q:num)) =
        (EVEN:num->bool)
        ((CARD:(num#num->bool)->num)
        {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                           (y:num) IN 1..(s:num) /\
                           (p:num) * (y:num) < (q:num) * (x:num) /\
                           (q:num) * (x:num) <=
                           (p:num) * (y:num) + (s:num)}) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,3,12;
    ((prime:num->bool) (q:num) /\
     (prime:num->bool) (p:num) /\
     (num_coprime:num#num->bool) ((q:num),(p:num)) /\
     2 * (s:num) + 1 = (q:num) /\
     2 * (r:num) + 1 = (p:num)
     ==> ((p:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (q:num)) =
         (EVEN:num->bool)
         ((CARD:(num#num->bool)->num)
         {(x:num),(y:num) | (x:num) IN 1..(s:num) /\
                            (y:num) IN 1..(r:num) /\
                            (p:num) * (x:num) < (q:num) * (y:num) /\
                            (q:num) * (y:num) <=
                            (p:num) * (x:num) + (s:num)}))
    ==> ((p:num) is_quadratic_residue
         (num_mod:num->num->num->bool) (q:num)) =
        (EVEN:num->bool)
        ((CARD:(num#num->bool)->num)
        {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                           (y:num) IN 1..(s:num) /\
                           (p:num) * (y:num) < (q:num) * (x:num) /\
                           (q:num) * (x:num) <=
                           (p:num) * (y:num) + (s:num)}) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),7,6,5,4,3,13;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "q:num";
     parse_term "p:num";
     parse_term "s:num";
     parse_term "r:num"] GAUSS_LEMMA_SYM)),7,6,5,4,3,14;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The main result.                                                          *)
(* ------------------------------------------------------------------------- *)

let RECIPROCITY_SET_LEMMA = Miz3_inline.prove
 (`!a b c d r s.
        a UNION b UNION c UNION d = (1..r) CROSS (1..s) /\
        PAIRWISE DISJOINT [a;b;c;d] /\ CARD b = CARD c
        ==> ((EVEN(CARD a) <=> EVEN(CARD d)) <=> ~(ODD r /\ ODD s))`,
  ("@binding:100/reciprocity.ml:626:4:RECIPROCITY_SET_LEMMA:0", {miz|!(a:num#num->bool) (b:num#num->bool) (c:num#num->bool) 
    (d:num#num->bool) (r:num) (s:num).
    (a:num#num->bool) UNION
    (b:num#num->bool) UNION
    (c:num#num->bool) UNION
    (d:num#num->bool) =
    (1..(r:num)) CROSS (1..(s:num)) /\
    (PAIRWISE:((num#num->bool)->(num#num->bool)->bool)->(num#num->bool)list->bool)
    (DISJOINT:(num#num->bool)->(num#num->bool)->bool)
    [(a:num#num->bool); (b:num#num->bool); (c:num#num->bool);
     (d:num#num->bool)] /\
    (CARD:(num#num->bool)->num) (b:num#num->bool) =
    (CARD:(num#num->bool)->num) (c:num#num->bool)
    ==> ((EVEN:num->bool)
         ((CARD:(num#num->bool)->num) (a:num#num->bool)) =
         (EVEN:num->bool)
         ((CARD:(num#num->bool)->num) (d:num#num->bool))) =
        ~((ODD:num->bool) (r:num) /\ (ODD:num->bool) (s:num)) [1]
proof
  !(b:num#num->bool) (c:num#num->bool) (a:num#num->bool) 
      (d:num#num->bool) (r:num) (s:num).
      (CARD:(num#num->bool)->num) (b:num#num->bool) =
      (CARD:(num#num->bool)->num) (c:num#num->bool)
      ==> (PAIRWISE:((num#num->bool)->(num#num->bool)->bool)->(num#num->bool)list->bool)
          (DISJOINT:(num#num->bool)->(num#num->bool)->bool)
          [(a:num#num->bool); (b:num#num->bool); (c:num#num->bool);
           (d:num#num->bool)]
      ==> (a:num#num->bool) UNION
          (b:num#num->bool) UNION
          (c:num#num->bool) UNION
          (d:num#num->bool) =
          (1..(r:num)) CROSS (1..(s:num))
      ==> ((EVEN:num->bool)
           ((CARD:(num#num->bool)->num) (a:num#num->bool)) =
           (EVEN:num->bool)
           ((CARD:(num#num->bool)->num) (d:num#num->bool))) =
          ~((ODD:num->bool) (r:num) /\ (ODD:num->bool) (s:num)) [2]
  proof
    let b c a d be num#num->bool;
    let r s be num;
    assume (CARD:(num#num->bool)->num) (b:num#num->bool) =
           (CARD:(num#num->bool)->num) (c:num#num->bool) [3];
    assume (PAIRWISE:((num#num->bool)->(num#num->bool)->bool)->(num#num->bool)list->bool)
           (DISJOINT:(num#num->bool)->(num#num->bool)->bool)
           [(a:num#num->bool); (b:num#num->bool); (c:num#num->bool);
            (d:num#num->bool)] [4];
    assume (a:num#num->bool) UNION
           (b:num#num->bool) UNION
           (c:num#num->bool) UNION
           (d:num#num->bool) =
           (1..(r:num)) CROSS (1..(s:num)) [5];
    (a:num#num->bool) SUBSET (1..(r:num)) CROSS (1..(s:num)) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),5,4;
    (FINITE:(num#num->bool)->bool) ((1..(r:num)) CROSS (1..(s:num))) /\
    (a:num#num->bool) SUBSET (1..(r:num)) CROSS (1..(s:num)) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [FINITE_CROSS; FINITE_NUMSEG]),5,4,3,6;
    ?(t:num#num->bool).
        (FINITE:(num#num->bool)->bool) (t:num#num->bool) /\
        (a:num#num->bool) SUBSET (t:num#num->bool) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "(1..r) CROSS (1..s)")),5,4,3,7;
    (FINITE:(num#num->bool)->bool) (a:num#num->bool) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),5,4,3,8;
    (b:num#num->bool) SUBSET (1..(r:num)) CROSS (1..(s:num)) [10]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),5,4;
    (FINITE:(num#num->bool)->bool) ((1..(r:num)) CROSS (1..(s:num))) /\
    (b:num#num->bool) SUBSET (1..(r:num)) CROSS (1..(s:num)) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [FINITE_CROSS; FINITE_NUMSEG]),5,4,3,10;
    ?(t:num#num->bool).
        (FINITE:(num#num->bool)->bool) (t:num#num->bool) /\
        (b:num#num->bool) SUBSET (t:num#num->bool) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "(1..r) CROSS (1..s)")),5,4,3,11;
    (FINITE:(num#num->bool)->bool) (b:num#num->bool) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),5,4,3,12;
    (c:num#num->bool) SUBSET (1..(r:num)) CROSS (1..(s:num)) [14]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),5,4;
    (FINITE:(num#num->bool)->bool) ((1..(r:num)) CROSS (1..(s:num))) /\
    (c:num#num->bool) SUBSET (1..(r:num)) CROSS (1..(s:num)) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [FINITE_CROSS; FINITE_NUMSEG]),5,4,3,14;
    ?(t:num#num->bool).
        (FINITE:(num#num->bool)->bool) (t:num#num->bool) /\
        (c:num#num->bool) SUBSET (t:num#num->bool) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "(1..r) CROSS (1..s)")),5,4,3,15;
    (FINITE:(num#num->bool)->bool) (c:num#num->bool) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),5,4,3,16;
    (d:num#num->bool) SUBSET (1..(r:num)) CROSS (1..(s:num)) [18]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),5,4;
    (FINITE:(num#num->bool)->bool) ((1..(r:num)) CROSS (1..(s:num))) /\
    (d:num#num->bool) SUBSET (1..(r:num)) CROSS (1..(s:num)) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [FINITE_CROSS; FINITE_NUMSEG]),5,4,3,18;
    ?(t:num#num->bool).
        (FINITE:(num#num->bool)->bool) (t:num#num->bool) /\
        (d:num#num->bool) SUBSET (t:num#num->bool) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "(1..r) CROSS (1..s)")),5,4,3,19;
    (FINITE:(num#num->bool)->bool) (d:num#num->bool) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),5,4,3,20;
    (FINITE:(num#num->bool)->bool) (a:num#num->bool) /\
    (FINITE:(num#num->bool)->bool) (b:num#num->bool) /\
    (FINITE:(num#num->bool)->bool) (c:num#num->bool) /\
    (FINITE:(num#num->bool)->bool) (d:num#num->bool) [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 4 (REPEAT STRIP_TAC),5,4,3,9,13,17,21;
    (FINITE:(num#num->bool)->bool) (d:num#num->bool)
    ==> (FINITE:(num#num->bool)->bool) (c:num#num->bool)
    ==> (FINITE:(num#num->bool)->bool) (b:num#num->bool)
    ==> (FINITE:(num#num->bool)->bool) (a:num#num->bool)
    ==> (CARD:(num#num->bool)->num) (a:num#num->bool) +
        (CARD:(num#num->bool)->num) (b:num#num->bool) +
        (CARD:(num#num->bool)->num) (c:num#num->bool) +
        (CARD:(num#num->bool)->num) (d:num#num->bool) =
        (r:num) * (s:num) [23]
    proof
      assume (FINITE:(num#num->bool)->bool) (d:num#num->bool) [24];
      assume (FINITE:(num#num->bool)->bool) (c:num#num->bool) [25];
      assume (FINITE:(num#num->bool)->bool) (b:num#num->bool) [26];
      assume (FINITE:(num#num->bool)->bool) (a:num#num->bool) [27];
      ((a:num#num->bool) INTER (b:num#num->bool) = {} /\
       (a:num#num->bool) INTER (c:num#num->bool) = {} /\
       (a:num#num->bool) INTER (d:num#num->bool) = {}) /\
      ((b:num#num->bool) INTER (c:num#num->bool) = {} /\
       (b:num#num->bool) INTER (d:num#num->bool) = {}) /\
      (c:num#num->bool) INTER (d:num#num->bool) = {}
      ==> (CARD:(num#num->bool)->num) (a:num#num->bool) +
          (CARD:(num#num->bool)->num) (b:num#num->bool) +
          (CARD:(num#num->bool)->num) (c:num#num->bool) +
          (CARD:(num#num->bool)->num) (d:num#num->bool) =
          (CARD:(num#num->bool)->num)
          ((a:num#num->bool) UNION
           (b:num#num->bool) UNION
           (c:num#num->bool) UNION
           (d:num#num->bool)) [28]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [CARD_UNION;
  FINITE_UNION;
  SET_RULE
    (parse_term
       "a INTER (b UNION c) = {} <=> a INTER b = {} /\\ a INTER c = {}")]),3,27,26,25,24;
      (ALL:((num#num->bool)->bool)->(num#num->bool)list->bool)
      ((DISJOINT:(num#num->bool)->(num#num->bool)->bool)
      (a:num#num->bool))
      [(b:num#num->bool); (c:num#num->bool); (d:num#num->bool)] /\
      (PAIRWISE:((num#num->bool)->(num#num->bool)->bool)->(num#num->bool)list->bool)
      (DISJOINT:(num#num->bool)->(num#num->bool)->bool)
      [(b:num#num->bool); (c:num#num->bool); (d:num#num->bool)]
      ==> (CARD:(num#num->bool)->num) (a:num#num->bool) +
          (CARD:(num#num->bool)->num) (b:num#num->bool) +
          (CARD:(num#num->bool)->num) (c:num#num->bool) +
          (CARD:(num#num->bool)->num) (d:num#num->bool) =
          (CARD:(num#num->bool)->num)
          ((a:num#num->bool) UNION
           (b:num#num->bool) UNION
           (c:num#num->bool) UNION
           (d:num#num->bool)) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIRWISE; DISJOINT; ALL]),3,27,26,25,24,28;
      (CARD:(num#num->bool)->num) (a:num#num->bool) +
      (CARD:(num#num->bool)->num) (b:num#num->bool) +
      (CARD:(num#num->bool)->num) (c:num#num->bool) +
      (CARD:(num#num->bool)->num) (d:num#num->bool) =
      (CARD:(num#num->bool)->num)
      ((a:num#num->bool) UNION
       (b:num#num->bool) UNION
       (c:num#num->bool) UNION
       (d:num#num->bool)) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [PAIRWISE]))),4,3,27,26,25,24,29;
      (CARD:(num#num->bool)->num)
      ((a:num#num->bool) UNION
       (b:num#num->bool) UNION
       (c:num#num->bool) UNION
       (d:num#num->bool)) =
      (r:num) * (s:num)
      ==> (CARD:(num#num->bool)->num) (a:num#num->bool) +
          (CARD:(num#num->bool)->num) (b:num#num->bool) +
          (CARD:(num#num->bool)->num) (c:num#num->bool) +
          (CARD:(num#num->bool)->num) (d:num#num->bool) =
          (r:num) * (s:num) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),4,3,27,26,25,24,30;
      (CARD:(num#num->bool)->num)
      ((a:num#num->bool) UNION
       (b:num#num->bool) UNION
       (c:num#num->bool) UNION
       (d:num#num->bool)) =
      (CARD:(num#num->bool)->num) ((1..(r:num)) CROSS (1..(s:num)))
      ==> (CARD:(num#num->bool)->num) (a:num#num->bool) +
          (CARD:(num#num->bool)->num) (b:num#num->bool) +
          (CARD:(num#num->bool)->num) (c:num#num->bool) +
          (CARD:(num#num->bool)->num) (d:num#num->bool) =
          (r:num) * (s:num) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [CARD_CROSS; CARD_NUMSEG_1; FINITE_NUMSEG]),4,3,27,26,25,24,31;
      (CARD:(num#num->bool)->num) (a:num#num->bool) +
      (CARD:(num#num->bool)->num) (b:num#num->bool) +
      (CARD:(num#num->bool)->num) (c:num#num->bool) +
      (CARD:(num#num->bool)->num) (d:num#num->bool) =
      (r:num) * (s:num) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (AP_TERM (parse_term "CARD:(num#num->bool)->num")))),5,4,3,27,26,25,24,32;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,27,26,25,24,33;
    (CARD:(num#num->bool)->num) (a:num#num->bool) +
    (CARD:(num#num->bool)->num) (b:num#num->bool) +
    (CARD:(num#num->bool)->num) (c:num#num->bool) +
    (CARD:(num#num->bool)->num) (d:num#num->bool) =
    (r:num) * (s:num) [34] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "FINITE(a:num#num->bool) /\\ FINITE(b:num#num->bool) /\\\n    FINITE(c:num#num->bool) /\\ FINITE(d:num#num->bool)")
  STRIP_ASSUME_TAC),5,4,3,22,23;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "CARD(a:num#num->bool) + CARD(b:num#num->bool) +\n                CARD(c:num#num->bool) + CARD(d:num#num->bool) = r * s")
  (fun th ->
     then_
       (then_ (MP_TAC (AP_TERM (parse_term "EVEN") th))
          (ASM_REWRITE_TAC [EVEN_ADD; GSYM NOT_EVEN; EVEN_MULT]))
       (CONV_TAC TAUT))),5,4,3,34;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let RECIPROCITY_SIMPLE = Miz3_inline.prove
 (`!p q r s.
        prime p /\
        prime q /\
        coprime (p,q) /\
        2 * r + 1 = p /\
        2 * s + 1 = q
        ==> ((q is_quadratic_residue (mod p) <=>
              p is_quadratic_residue (mod q)) <=>
             ~(ODD r /\ ODD s))`,
  ("@binding:100/reciprocity.ml:654:4:RECIPROCITY_SIMPLE:0", {miz|!(p:num) (q:num) (r:num) (s:num).
    (prime:num->bool) (p:num) /\
    (prime:num->bool) (q:num) /\
    (num_coprime:num#num->bool) ((p:num),(q:num)) /\
    2 * (r:num) + 1 = (p:num) /\
    2 * (s:num) + 1 = (q:num)
    ==> (((q:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (p:num)) =
         ((p:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (q:num))) =
        ~((ODD:num->bool) (r:num) /\ (ODD:num->bool) (s:num)) [1]
proof
  !(p:num) (q:num) (r:num) (s:num).
      2 * (s:num) + 1 = (q:num)
      ==> 2 * (r:num) + 1 = (p:num)
      ==> (num_coprime:num#num->bool) ((p:num),(q:num))
      ==> (prime:num->bool) (q:num)
      ==> (prime:num->bool) (p:num)
      ==> (((q:num) is_quadratic_residue
            (num_mod:num->num->num->bool) (p:num)) =
           ((p:num) is_quadratic_residue
            (num_mod:num->num->num->bool) (q:num))) =
          ~((ODD:num->bool) (r:num) /\ (ODD:num->bool) (s:num)) [2]
  proof
    let p q r s be num;
    assume 2 * (s:num) + 1 = (q:num) [3];
    assume 2 * (r:num) + 1 = (p:num) [4];
    assume (num_coprime:num#num->bool) ((p:num),(q:num)) [5];
    assume (prime:num->bool) (q:num) [6];
    assume (prime:num->bool) (p:num) [7];
    !(x:num) (y:num).
        ((x:num) IN 1..(r:num) /\
         (y:num) IN 1..(s:num) /\
         (q:num) * (x:num) < (p:num) * (y:num) /\
         (p:num) * (y:num) <= (q:num) * (x:num) + (r:num) \/
         (x:num) IN 1..(r:num) /\
         (y:num) IN 1..(s:num) /\
         (q:num) * (x:num) + (r:num) < (p:num) * (y:num) \/
         (x:num) IN 1..(r:num) /\
         (y:num) IN 1..(s:num) /\
         (p:num) * (y:num) + (s:num) < (q:num) * (x:num) \/
         (x:num) IN 1..(r:num) /\
         (y:num) IN 1..(s:num) /\
         (p:num) * (y:num) < (q:num) * (x:num) /\
         (q:num) * (x:num) <= (p:num) * (y:num) + (s:num)) =
        ((x:num) IN 1..(r:num) /\ (y:num) IN 1..(s:num)) [8]
    proof
      let x y be num;
      (y:num) IN 1..(s:num)
      ==> (x:num) IN 1..(r:num)
      ==> ((x:num) IN 1..(r:num) /\
           (y:num) IN 1..(s:num) /\
           (q:num) * (x:num) < (p:num) * (y:num) /\
           (p:num) * (y:num) <= (q:num) * (x:num) + (r:num) \/
           (x:num) IN 1..(r:num) /\
           (y:num) IN 1..(s:num) /\
           (q:num) * (x:num) + (r:num) < (p:num) * (y:num) \/
           (x:num) IN 1..(r:num) /\
           (y:num) IN 1..(s:num) /\
           (p:num) * (y:num) + (s:num) < (q:num) * (x:num) \/
           (x:num) IN 1..(r:num) /\
           (y:num) IN 1..(s:num) /\
           (p:num) * (y:num) < (q:num) * (x:num) /\
           (q:num) * (x:num) <= (p:num) * (y:num) + (s:num)) =
          ((x:num) IN 1..(r:num) /\ (y:num) IN 1..(s:num)) [9]
      proof
        assume (y:num) IN 1..(s:num) [10];
        assume (x:num) IN 1..(r:num) [11];
        (num_divides:num->num->bool) (p:num) (q:num) ==> (F:bool) [12]
        proof
          assume (num_divides:num->num->bool) (p:num) (q:num) [13];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_REFL; PRIME_1; coprime]),7,6,5,4,3,11,10,13;
        (num_divides:num->num->bool) (p:num) (x:num) ==> (F:bool) [14]
        proof
          assume (num_divides:num->num->bool) (p:num) (x:num) [15];
          1 <= (x:num) /\ (x:num) <= (r:num)
          ==> ~(2 * (r:num) + 1 <= (x:num) \/ (x:num) = 0) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ARITH_TAC),7,6,5,4,3,10;
          1 <= (x:num) /\ (x:num) <= (r:num)
          ==> ~((p:num) <= (x:num) \/ (x:num) = 0) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "p"),7,6,5,4,3,10,16;
          (x:num) IN 1..(r:num)
          ==> (p:num) <= (x:num) \/ (x:num) = 0
          ==> (F:bool) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_NUMSEG]),7,6,5,4,3,10,17;
          (p:num) <= (x:num) \/ (x:num) = 0 ==> (F:bool) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "x IN 1..r")),7,6,5,4,3,11,10,18;
          (F:bool) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE))),7,6,5,4,3,11,10,15,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),7,6,5,4,3,11,10,15,20;
        ~((num_divides:num->num->bool) (p:num) (q:num) \/
          (num_divides:num->num->bool) (p:num) (x:num)) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),7,6,5,4,3,11,10,12,14;
        (num_divides:num->num->bool) (p:num) ((q:num) * (x:num)) =
        (num_divides:num->num->bool) (p:num) ((p:num) * (y:num))
        ==> (F:bool) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PRIME_DIVPROD_EQ; DIVIDES_REFL]),7,6,5,4,3,11,10,21;
        ~((q:num) * (x:num) = (p:num) * (y:num)) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "(divides) p")))),7,6,5,4,3,11,10,22;
        (q:num) * (x:num) < (p:num) * (y:num) /\
        (p:num) * (y:num) <= (q:num) * (x:num) + (r:num) \/
        (q:num) * (x:num) + (r:num) < (p:num) * (y:num) \/
        (p:num) * (y:num) + (s:num) < (q:num) * (x:num) \/
        (p:num) * (y:num) < (q:num) * (x:num) /\
        (q:num) * (x:num) <= (p:num) * (y:num) + (s:num) [24] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "~(q * x = p * y)")
  (fun th -> then_ (MP_TAC th) ARITH_TAC)),7,6,5,4,3,11,10,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),7,6,5,4,3,11,10,24;
      ~((y:num) IN 1..(s:num))
      ==> (x:num) IN 1..(r:num)
      ==> ((x:num) IN 1..(r:num) /\
           (y:num) IN 1..(s:num) /\
           (q:num) * (x:num) < (p:num) * (y:num) /\
           (p:num) * (y:num) <= (q:num) * (x:num) + (r:num) \/
           (x:num) IN 1..(r:num) /\
           (y:num) IN 1..(s:num) /\
           (q:num) * (x:num) + (r:num) < (p:num) * (y:num) \/
           (x:num) IN 1..(r:num) /\
           (y:num) IN 1..(s:num) /\
           (p:num) * (y:num) + (s:num) < (q:num) * (x:num) \/
           (x:num) IN 1..(r:num) /\
           (y:num) IN 1..(s:num) /\
           (p:num) * (y:num) < (q:num) * (x:num) /\
           (q:num) * (x:num) <= (p:num) * (y:num) + (s:num)) =
          ((x:num) IN 1..(r:num) /\ (y:num) IN 1..(s:num)) [25]
      proof
        assume ~((y:num) IN 1..(s:num)) [26];
        assume (x:num) IN 1..(r:num) [27];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),7,6,5,4,3,27,26;
      (y:num) IN 1..(s:num)
      ==> ~((x:num) IN 1..(r:num))
      ==> ((x:num) IN 1..(r:num) /\
           (y:num) IN 1..(s:num) /\
           (q:num) * (x:num) < (p:num) * (y:num) /\
           (p:num) * (y:num) <= (q:num) * (x:num) + (r:num) \/
           (x:num) IN 1..(r:num) /\
           (y:num) IN 1..(s:num) /\
           (q:num) * (x:num) + (r:num) < (p:num) * (y:num) \/
           (x:num) IN 1..(r:num) /\
           (y:num) IN 1..(s:num) /\
           (p:num) * (y:num) + (s:num) < (q:num) * (x:num) \/
           (x:num) IN 1..(r:num) /\
           (y:num) IN 1..(s:num) /\
           (p:num) * (y:num) < (q:num) * (x:num) /\
           (q:num) * (x:num) <= (p:num) * (y:num) + (s:num)) =
          ((x:num) IN 1..(r:num) /\ (y:num) IN 1..(s:num)) [28]
      proof
        assume (y:num) IN 1..(s:num) [29];
        assume ~((x:num) IN 1..(r:num)) [30];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),7,6,5,4,3,30,29;
      ~((y:num) IN 1..(s:num))
      ==> ~((x:num) IN 1..(r:num))
      ==> ((x:num) IN 1..(r:num) /\
           (y:num) IN 1..(s:num) /\
           (q:num) * (x:num) < (p:num) * (y:num) /\
           (p:num) * (y:num) <= (q:num) * (x:num) + (r:num) \/
           (x:num) IN 1..(r:num) /\
           (y:num) IN 1..(s:num) /\
           (q:num) * (x:num) + (r:num) < (p:num) * (y:num) \/
           (x:num) IN 1..(r:num) /\
           (y:num) IN 1..(s:num) /\
           (p:num) * (y:num) + (s:num) < (q:num) * (x:num) \/
           (x:num) IN 1..(r:num) /\
           (y:num) IN 1..(s:num) /\
           (p:num) * (y:num) < (q:num) * (x:num) /\
           (q:num) * (x:num) <= (p:num) * (y:num) + (s:num)) =
          ((x:num) IN 1..(r:num) /\ (y:num) IN 1..(s:num)) [31]
      proof
        assume ~((y:num) IN 1..(s:num)) [32];
        assume ~((x:num) IN 1..(r:num)) [33];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),7,6,5,4,3,33,32;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "x IN 1..r"; parse_term "y IN 1..s"]),7,6,5,4,3,9,25,28,31;
    !(p1:num) (p2:num).
        ((p1:num) IN 1..(r:num) /\
         (p2:num) IN 1..(s:num) /\
         (q:num) * (p1:num) < (p:num) * (p2:num) /\
         (p:num) * (p2:num) <= (q:num) * (p1:num) + (r:num) \/
         (p1:num) IN 1..(r:num) /\
         (p2:num) IN 1..(s:num) /\
         (q:num) * (p1:num) + (r:num) < (p:num) * (p2:num) \/
         (p1:num) IN 1..(r:num) /\
         (p2:num) IN 1..(s:num) /\
         (p:num) * (p2:num) + (s:num) < (q:num) * (p1:num) \/
         (p1:num) IN 1..(r:num) /\
         (p2:num) IN 1..(s:num) /\
         (p:num) * (p2:num) < (q:num) * (p1:num) /\
         (q:num) * (p1:num) <= (p:num) * (p2:num) + (s:num)) =
        ((p1:num) IN 1..(r:num) /\ (p2:num) IN 1..(s:num)) [34]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "y:num"]),7,6,5,4,3,8;
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (q:num) * (x:num) < (p:num) * (y:num) /\
                       (p:num) * (y:num) <= (q:num) * (x:num) + (r:num)} UNION
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (q:num) * (x:num) + (r:num) < (p:num) * (y:num)} UNION
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (p:num) * (y:num) + (s:num) < (q:num) * (x:num)} UNION
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (p:num) * (y:num) < (q:num) * (x:num) /\
                       (q:num) * (x:num) <= (p:num) * (y:num) + (s:num)} =
    (1..(r:num)) CROSS (1..(s:num)) [35] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [PAIRWISE;
  DISJOINT;
  EXTENSION;
  NOT_IN_EMPTY;
  FORALL_PAIR_THM;
  ALL;
  IN_UNION;
  IN_CROSS;
  IN_ELIM_PAIR_THM;
  IN_INTER]),7,6,5,4,3,34;
    ((!(p1:num) (p2:num).
          ~(((p1:num) IN 1..(r:num) /\
             (p2:num) IN 1..(s:num) /\
             (q:num) * (p1:num) < (p:num) * (p2:num) /\
             (p:num) * (p2:num) <= (q:num) * (p1:num) + (r:num)) /\
            (p1:num) IN 1..(r:num) /\
            (p2:num) IN 1..(s:num) /\
            (q:num) * (p1:num) + (r:num) < (p:num) * (p2:num))) /\
     (!(p1:num) (p2:num).
          ~(((p1:num) IN 1..(r:num) /\
             (p2:num) IN 1..(s:num) /\
             (q:num) * (p1:num) < (p:num) * (p2:num) /\
             (p:num) * (p2:num) <= (q:num) * (p1:num) + (r:num)) /\
            (p1:num) IN 1..(r:num) /\
            (p2:num) IN 1..(s:num) /\
            (p:num) * (p2:num) + (s:num) < (q:num) * (p1:num))) /\
     (!(p1:num) (p2:num).
          ~(((p1:num) IN 1..(r:num) /\
             (p2:num) IN 1..(s:num) /\
             (q:num) * (p1:num) < (p:num) * (p2:num) /\
             (p:num) * (p2:num) <= (q:num) * (p1:num) + (r:num)) /\
            (p1:num) IN 1..(r:num) /\
            (p2:num) IN 1..(s:num) /\
            (p:num) * (p2:num) < (q:num) * (p1:num) /\
            (q:num) * (p1:num) <= (p:num) * (p2:num) + (s:num)))) /\
    ((!(p1:num) (p2:num).
          ~(((p1:num) IN 1..(r:num) /\
             (p2:num) IN 1..(s:num) /\
             (q:num) * (p1:num) + (r:num) < (p:num) * (p2:num)) /\
            (p1:num) IN 1..(r:num) /\
            (p2:num) IN 1..(s:num) /\
            (p:num) * (p2:num) + (s:num) < (q:num) * (p1:num))) /\
     (!(p1:num) (p2:num).
          ~(((p1:num) IN 1..(r:num) /\
             (p2:num) IN 1..(s:num) /\
             (q:num) * (p1:num) + (r:num) < (p:num) * (p2:num)) /\
            (p1:num) IN 1..(r:num) /\
            (p2:num) IN 1..(s:num) /\
            (p:num) * (p2:num) < (q:num) * (p1:num) /\
            (q:num) * (p1:num) <= (p:num) * (p2:num) + (s:num)))) /\
    (!(p1:num) (p2:num).
         ~(((p1:num) IN 1..(r:num) /\
            (p2:num) IN 1..(s:num) /\
            (p:num) * (p2:num) + (s:num) < (q:num) * (p1:num)) /\
           (p1:num) IN 1..(r:num) /\
           (p2:num) IN 1..(s:num) /\
           (p:num) * (p2:num) < (q:num) * (p1:num) /\
           (q:num) * (p1:num) <= (p:num) * (p2:num) + (s:num))) [36]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),7,6,5,4,3;
    (PAIRWISE:((num#num->bool)->(num#num->bool)->bool)->(num#num->bool)list->bool)
    (DISJOINT:(num#num->bool)->(num#num->bool)->bool)
    [{(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                        (y:num) IN 1..(s:num) /\
                        (q:num) * (x:num) < (p:num) * (y:num) /\
                        (p:num) * (y:num) <=
                        (q:num) * (x:num) + (r:num)};
     {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                        (y:num) IN 1..(s:num) /\
                        (q:num) * (x:num) + (r:num) < (p:num) * (y:num)};
     {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                        (y:num) IN 1..(s:num) /\
                        (p:num) * (y:num) + (s:num) < (q:num) * (x:num)};
     {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                        (y:num) IN 1..(s:num) /\
                        (p:num) * (y:num) < (q:num) * (x:num) /\
                        (q:num) * (x:num) <=
                        (p:num) * (y:num) + (s:num)}] [37] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [PAIRWISE;
  DISJOINT;
  EXTENSION;
  NOT_IN_EMPTY;
  FORALL_PAIR_THM;
  ALL;
  IN_UNION;
  IN_CROSS;
  IN_ELIM_PAIR_THM;
  IN_INTER]),7,6,5,4,3,36;
    !(x:num) (y:num).
        (1 <= (x:num) /\ (x:num) <= (r:num)) /\
        (1 <= (y:num) /\ (y:num) <= (s:num)) /\
        (q:num) * (x:num) + (r:num) < (p:num) * (y:num)
        ==> ((1 <= ((r:num) + 1) - (x:num) /\
              ((r:num) + 1) - (x:num) <= (r:num)) /\
             (1 <= ((s:num) + 1) - (y:num) /\
              ((s:num) + 1) - (y:num) <= (s:num)) /\
             (p:num) * (((s:num) + 1) - (y:num)) + (s:num) <
             (q:num) * (((r:num) + 1) - (x:num))) /\
            ((r:num) + 1) - (((r:num) + 1) - (x:num)) = (x:num) /\
            ((s:num) + 1) - (((s:num) + 1) - (y:num)) = (y:num) [38]
    proof
      let x y be num;
      (q:num) * (x:num) + (r:num) < (p:num) * (y:num)
      ==> (y:num) <= (s:num)
      ==> 1 <= (y:num)
      ==> (x:num) <= (r:num)
      ==> 1 <= (x:num)
      ==> (p:num) * ((s:num) + 1) - (p:num) * (y:num) + (s:num) <
          (q:num) * ((r:num) + 1) - (q:num) * (x:num) [39]
      proof
        assume (q:num) * (x:num) + (r:num) < (p:num) * (y:num) [40];
        assume (y:num) <= (s:num) [41];
        assume 1 <= (y:num) [42];
        assume (x:num) <= (r:num) [43];
        assume 1 <= (x:num) [44];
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
            (2 * (s:num) + 1) * ((r:num) + 1) [45]
        proof
          assume (2 * (s:num) + 1) * (x:num) + (r:num) <
                 (2 * (r:num) + 1) * (y:num) [46];
          assume (y:num) <= (s:num) [47];
          assume 1 <= (y:num) [48];
          assume (x:num) <= (r:num) [49];
          assume 1 <= (x:num) [50];
          assume (num_coprime:num#num->bool)
                 (2 * (r:num) + 1,2 * (s:num) + 1) [51];
          assume (prime:num->bool) (2 * (s:num) + 1) [52];
          assume (prime:num->bool) (2 * (r:num) + 1) [53];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),53,52,51,50,49,48,47,46;
        (q:num) * (x:num) + (p:num) * ((s:num) + 1) + (s:num) <
        (p:num) * (y:num) + (q:num) * ((r:num) + 1) [54]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM))),7,6,5,4,3,44,43,42,41,40,45;
        (p:num) * (y:num) <= (p:num) * ((s:num) + 1) /\
        (q:num) * (x:num) + (p:num) * ((s:num) + 1) + (s:num) <
        (p:num) * (y:num) + (q:num) * ((r:num) + 1) [55]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [LE_MULT_LCANCEL; ARITH_RULE (parse_term "x <= r ==> x <= r + 1")]),7,6,5,4,3,44,43,42,41,40,54;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term "x <= y /\\ v + y + z < x + u ==> (y - x) + z < u - v"))),7,6,5,4,3,44,43,42,41,40,55;
      (1 <= (x:num) /\ (x:num) <= (r:num)) /\
      (1 <= (y:num) /\ (y:num) <= (s:num)) /\
      (q:num) * (x:num) + (r:num) < (p:num) * (y:num)
      ==> (p:num) * ((s:num) + 1) - (p:num) * (y:num) + (s:num) <
          (q:num) * ((r:num) + 1) - (q:num) * (x:num) [56]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),7,6,5,4,3,39;
      (1 <= (x:num) /\ (x:num) <= (r:num)) /\
      (1 <= (y:num) /\ (y:num) <= (s:num)) /\
      (q:num) * (x:num) + (r:num) < (p:num) * (y:num)
      ==> (p:num) * (((s:num) + 1) - (y:num)) + (s:num) <
          (q:num) * (((r:num) + 1) - (x:num)) [57]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_SUB_DISTRIB]),7,6,5,4,3,56;
      (1 <= (x:num) /\ (x:num) <= (r:num)) /\
      (1 <= (y:num) /\ (y:num) <= (s:num)) /\
      (q:num) * (x:num) + (r:num) < (p:num) * (y:num)
      ==> (1 <= ((r:num) + 1) - (x:num) /\
           ((r:num) + 1) - (x:num) <= (r:num)) /\
          (1 <= ((s:num) + 1) - (y:num) /\
           ((s:num) + 1) - (y:num) <= (s:num)) /\
          (p:num) * (((s:num) + 1) - (y:num)) + (s:num) <
          (q:num) * (((r:num) + 1) - (x:num)) [58]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC
  [ARITH_RULE
     (parse_term
        "1 <= x /\\ x <= y ==> 1 <= (y + 1) - x /\\ (y + 1) - x <= y")]),7,6,5,4,3,57;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [ARITH_RULE (parse_term "x <= y ==> (y + 1) - ((y + 1) - x) = x")]),7,6,5,4,3,58;
    !(p1:num) (p2:num).
        (1 <= (p1:num) /\ (p1:num) <= (r:num)) /\
        (1 <= (p2:num) /\ (p2:num) <= (s:num)) /\
        (q:num) * (p1:num) + (r:num) < (p:num) * (p2:num)
        ==> ((1 <= ((r:num) + 1) - (p1:num) /\
              ((r:num) + 1) - (p1:num) <= (r:num)) /\
             (1 <= ((s:num) + 1) - (p2:num) /\
              ((s:num) + 1) - (p2:num) <= (s:num)) /\
             (p:num) * (((s:num) + 1) - (p2:num)) + (s:num) <
             (q:num) * (((r:num) + 1) - (p1:num))) /\
            ((r:num) + 1) - (((r:num) + 1) - (p1:num)) = (p1:num) /\
            ((s:num) + 1) - (((s:num) + 1) - (p2:num)) = (p2:num) [59]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "y:num"]),7,6,5,4,3,38;
    !(x:num) (y:num).
        (1 <= (x:num) /\ (x:num) <= (r:num)) /\
        (1 <= (y:num) /\ (y:num) <= (s:num)) /\
        (p:num) * (y:num) + (s:num) < (q:num) * (x:num)
        ==> ((1 <= ((r:num) + 1) - (x:num) /\
              ((r:num) + 1) - (x:num) <= (r:num)) /\
             (1 <= ((s:num) + 1) - (y:num) /\
              ((s:num) + 1) - (y:num) <= (s:num)) /\
             (q:num) * (((r:num) + 1) - (x:num)) + (r:num) <
             (p:num) * (((s:num) + 1) - (y:num))) /\
            ((r:num) + 1) - (((r:num) + 1) - (x:num)) = (x:num) /\
            ((s:num) + 1) - (((s:num) + 1) - (y:num)) = (y:num) [60]
    proof
      let x y be num;
      (p:num) * (y:num) + (s:num) < (q:num) * (x:num)
      ==> (y:num) <= (s:num)
      ==> 1 <= (y:num)
      ==> (x:num) <= (r:num)
      ==> 1 <= (x:num)
      ==> (q:num) * ((r:num) + 1) - (q:num) * (x:num) + (r:num) <
          (p:num) * ((s:num) + 1) - (p:num) * (y:num) [61]
      proof
        assume (p:num) * (y:num) + (s:num) < (q:num) * (x:num) [62];
        assume (y:num) <= (s:num) [63];
        assume 1 <= (y:num) [64];
        assume (x:num) <= (r:num) [65];
        assume 1 <= (x:num) [66];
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
            (2 * (r:num) + 1) * ((s:num) + 1) [67]
        proof
          assume (2 * (r:num) + 1) * (y:num) + (s:num) <
                 (2 * (s:num) + 1) * (x:num) [68];
          assume (y:num) <= (s:num) [69];
          assume 1 <= (y:num) [70];
          assume (x:num) <= (r:num) [71];
          assume 1 <= (x:num) [72];
          assume (num_coprime:num#num->bool)
                 (2 * (r:num) + 1,2 * (s:num) + 1) [73];
          assume (prime:num->bool) (2 * (s:num) + 1) [74];
          assume (prime:num->bool) (2 * (r:num) + 1) [75];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),75,74,73,72,71,70,69,68;
        (p:num) * (y:num) + (q:num) * ((r:num) + 1) + (r:num) <
        (q:num) * (x:num) + (p:num) * ((s:num) + 1) [76]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM))),7,6,5,4,3,66,65,64,63,62,67;
        (q:num) * (x:num) <= (q:num) * ((r:num) + 1) /\
        (p:num) * (y:num) + (q:num) * ((r:num) + 1) + (r:num) <
        (q:num) * (x:num) + (p:num) * ((s:num) + 1) [77]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [LE_MULT_LCANCEL; ARITH_RULE (parse_term "x <= r ==> x <= r + 1")]),7,6,5,4,3,66,65,64,63,62,76;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term "x <= y /\\ v + y + z < x + u ==> (y - x) + z < u - v"))),7,6,5,4,3,66,65,64,63,62,77;
      (1 <= (x:num) /\ (x:num) <= (r:num)) /\
      (1 <= (y:num) /\ (y:num) <= (s:num)) /\
      (p:num) * (y:num) + (s:num) < (q:num) * (x:num)
      ==> (q:num) * ((r:num) + 1) - (q:num) * (x:num) + (r:num) <
          (p:num) * ((s:num) + 1) - (p:num) * (y:num) [78]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),7,6,5,4,3,61;
      (1 <= (x:num) /\ (x:num) <= (r:num)) /\
      (1 <= (y:num) /\ (y:num) <= (s:num)) /\
      (p:num) * (y:num) + (s:num) < (q:num) * (x:num)
      ==> (q:num) * (((r:num) + 1) - (x:num)) + (r:num) <
          (p:num) * (((s:num) + 1) - (y:num)) [79]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_SUB_DISTRIB]),7,6,5,4,3,78;
      (1 <= (x:num) /\ (x:num) <= (r:num)) /\
      (1 <= (y:num) /\ (y:num) <= (s:num)) /\
      (p:num) * (y:num) + (s:num) < (q:num) * (x:num)
      ==> (1 <= ((r:num) + 1) - (x:num) /\
           ((r:num) + 1) - (x:num) <= (r:num)) /\
          (1 <= ((s:num) + 1) - (y:num) /\
           ((s:num) + 1) - (y:num) <= (s:num)) /\
          (q:num) * (((r:num) + 1) - (x:num)) + (r:num) <
          (p:num) * (((s:num) + 1) - (y:num)) [80]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC
  [ARITH_RULE
     (parse_term
        "1 <= x /\\ x <= y ==> 1 <= (y + 1) - x /\\ (y + 1) - x <= y")]),7,6,5,4,3,79;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [ARITH_RULE (parse_term "x <= y ==> (y + 1) - ((y + 1) - x) = x")]),7,6,5,4,3,80;
    !(p1:num) (p2:num).
        (1 <= (p1:num) /\ (p1:num) <= (r:num)) /\
        (1 <= (p2:num) /\ (p2:num) <= (s:num)) /\
        (p:num) * (p2:num) + (s:num) < (q:num) * (p1:num)
        ==> ((1 <= ((r:num) + 1) - (p1:num) /\
              ((r:num) + 1) - (p1:num) <= (r:num)) /\
             (1 <= ((s:num) + 1) - (p2:num) /\
              ((s:num) + 1) - (p2:num) <= (s:num)) /\
             (q:num) * (((r:num) + 1) - (p1:num)) + (r:num) <
             (p:num) * (((s:num) + 1) - (p2:num))) /\
            ((r:num) + 1) - (((r:num) + 1) - (p1:num)) = (p1:num) /\
            ((s:num) + 1) - (((s:num) + 1) - (p2:num)) = (p2:num) [81]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "y:num"]),7,6,5,4,3,60;
    (!(p1:num) (p2:num).
         (1 <= (p1:num) /\ (p1:num) <= (r:num)) /\
         (1 <= (p2:num) /\ (p2:num) <= (s:num)) /\
         (q:num) * (p1:num) + (r:num) < (p:num) * (p2:num)
         ==> ((1 <= ((r:num) + 1) - (p1:num) /\
               ((r:num) + 1) - (p1:num) <= (r:num)) /\
              (1 <= ((s:num) + 1) - (p2:num) /\
               ((s:num) + 1) - (p2:num) <= (s:num)) /\
              (p:num) * (((s:num) + 1) - (p2:num)) + (s:num) <
              (q:num) * (((r:num) + 1) - (p1:num))) /\
             ((r:num) + 1) - (((r:num) + 1) - (p1:num)) = (p1:num) /\
             ((s:num) + 1) - (((s:num) + 1) - (p2:num)) = (p2:num)) /\
    (!(p1:num) (p2:num).
         (1 <= (p1:num) /\ (p1:num) <= (r:num)) /\
         (1 <= (p2:num) /\ (p2:num) <= (s:num)) /\
         (p:num) * (p2:num) + (s:num) < (q:num) * (p1:num)
         ==> ((1 <= ((r:num) + 1) - (p1:num) /\
               ((r:num) + 1) - (p1:num) <= (r:num)) /\
              (1 <= ((s:num) + 1) - (p2:num) /\
               ((s:num) + 1) - (p2:num) <= (s:num)) /\
              (q:num) * (((r:num) + 1) - (p1:num)) + (r:num) <
              (p:num) * (((s:num) + 1) - (p2:num))) /\
             ((r:num) + 1) - (((r:num) + 1) - (p1:num)) = (p1:num) /\
             ((s:num) + 1) - (((s:num) + 1) - (p2:num)) = (p2:num)) [82]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,3,59,81;
    ((((/\) :bool->bool->bool)
    (((!) :(num#num->bool)->bool)
     (\(x :num#num).
      ((((==>) :bool->bool->bool)
        ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
         ((GSPEC :(num#num->bool)->num#num->bool)
          (\(v :num#num).
           (((?) :(num->bool)->bool)
            (\(x :num).
             (((?) :(num->bool)->bool)
              (\(y :num).
               ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (r :num))))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (y :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (s :num))))
                   ((((<) :num->num->bool)
                     ((((+) :num->num->num)
                       ((((*) :num->num->num) (q :num)) (x :num)))
                      (r :num)))
                    ((((*) :num->num->num) (p :num)) (y :num))))))
                ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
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
                     ((((,) :num->num->num#num) (x :num)) (y :num))))
                   ((((,) :num->num->num#num)
                     ((((-) :num->num->num)
                       ((((+) :num->num->num) (r :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))) (x :num)))
                    ((((-) :num->num->num)
                      ((((+) :num->num->num) (s :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))) (y :num))))))))))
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
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (r :num))))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (y :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (s :num))))
                    ((((<) :num->num->bool)
                      ((((+) :num->num->num)
                        ((((*) :num->num->num) (p :num)) (y :num)))
                       (s :num)))
                     ((((*) :num->num->num) (q :num)) (x :num))))))
                 ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
        ((((=) :num#num->num#num->bool)
          (((GABS :((num#num->num#num)->bool)->num#num->num#num)
            (\(f :num#num->num#num).
             (((!) :(num->bool)->bool)
              (\(x :num).
               (((!) :(num->bool)->bool)
                (\(y :num).
                 (((GEQ :num#num->num#num->bool)
                   ((f :num#num->num#num)
                    ((((,) :num->num->num#num) (x :num)) (y :num))))
                  ((((,) :num->num->num#num)
                    ((((-) :num->num->num)
                      ((((+) :num->num->num) (r :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))) (x :num)))
                   ((((-) :num->num->num)
                     ((((+) :num->num->num) (s :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))) (y :num))))))))))
           (((GABS :((num#num->num#num)->bool)->num#num->num#num)
             (\(f :num#num->num#num).
              (((!) :(num->bool)->bool)
               (\(x :num).
                (((!) :(num->bool)->bool)
                 (\(y :num).
                  (((GEQ :num#num->num#num->bool)
                    ((f :num#num->num#num)
                     ((((,) :num->num->num#num) (x :num)) (y :num))))
                   ((((,) :num->num->num#num)
                     ((((-) :num->num->num)
                       ((((+) :num->num->num) (r :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))) (x :num)))
                    ((((-) :num->num->num)
                      ((((+) :num->num->num) (s :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))) (y :num))))))))))
            (x :num#num)))) (x :num#num)))))))
    (((!) :(num#num->bool)->bool)
    (\(y :num#num).
     ((((==>) :bool->bool->bool)
       ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
        ((GSPEC :(num#num->bool)->num#num->bool)
         (\(v :num#num).
          (((?) :(num->bool)->bool)
           (\(x :num).
            (((?) :(num->bool)->bool)
             (\(y :num).
              ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (r :num))))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (y :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (s :num))))
                  ((((<) :num->num->bool)
                    ((((+) :num->num->num)
                      ((((*) :num->num->num) (p :num)) (y :num)))
                     (s :num)))
                   ((((*) :num->num->num) (q :num)) (x :num))))))
               ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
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
                    ((((,) :num->num->num#num) (x :num)) (y :num))))
                  ((((,) :num->num->num#num)
                    ((((-) :num->num->num)
                      ((((+) :num->num->num) (r :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))) (x :num)))
                   ((((-) :num->num->num)
                     ((((+) :num->num->num) (s :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))) (y :num))))))))))
           (y :num#num)))
         ((GSPEC :(num#num->bool)->num#num->bool)
          (\(v :num#num).
           (((?) :(num->bool)->bool)
            (\(x :num).
             (((?) :(num->bool)->bool)
              (\(y :num).
               ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (r :num))))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (y :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (s :num))))
                   ((((<) :num->num->bool)
                     ((((+) :num->num->num)
                       ((((*) :num->num->num) (q :num)) (x :num)))
                      (r :num)))
                    ((((*) :num->num->num) (p :num)) (y :num))))))
                ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
       ((((=) :num#num->num#num->bool)
         (((GABS :((num#num->num#num)->bool)->num#num->num#num)
           (\(f :num#num->num#num).
            (((!) :(num->bool)->bool)
             (\(x :num).
              (((!) :(num->bool)->bool)
               (\(y :num).
                (((GEQ :num#num->num#num->bool)
                  ((f :num#num->num#num)
                   ((((,) :num->num->num#num) (x :num)) (y :num))))
                 ((((,) :num->num->num#num)
                   ((((-) :num->num->num)
                     ((((+) :num->num->num) (r :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))) (x :num)))
                  ((((-) :num->num->num)
                    ((((+) :num->num->num) (s :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (y :num))))))))))
          (((GABS :((num#num->num#num)->bool)->num#num->num#num)
            (\(f :num#num->num#num).
             (((!) :(num->bool)->bool)
              (\(x :num).
               (((!) :(num->bool)->bool)
                (\(y :num).
                 (((GEQ :num#num->num#num->bool)
                   ((f :num#num->num#num)
                    ((((,) :num->num->num#num) (x :num)) (y :num))))
                  ((((,) :num->num->num#num)
                    ((((-) :num->num->num)
                      ((((+) :num->num->num) (r :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))) (x :num)))
                   ((((-) :num->num->num)
                     ((((+) :num->num->num) (s :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))) (y :num))))))))))
           (y :num#num)))) (y :num#num))))))) [83]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_NUMSEG; PAIR_EQ]),7,6,5,4,3,82;
    ((((/\) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((FINITE :(num#num->bool)->bool)
         ((GSPEC :(num#num->bool)->num#num->bool)
          (\(v :num#num).
           (((?) :(num->bool)->bool)
            (\(x :num).
             (((?) :(num->bool)->bool)
              (\(y :num).
               ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (r :num))))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (y :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (s :num))))
                   ((((<) :num->num->bool)
                     ((((+) :num->num->num)
                       ((((*) :num->num->num) (q :num)) (x :num)))
                      (r :num)))
                    ((((*) :num->num->num) (p :num)) (y :num))))))
                ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
       ((FINITE :(num#num->bool)->bool)
        ((GSPEC :(num#num->bool)->num#num->bool)
         (\(v :num#num).
          (((?) :(num->bool)->bool)
           (\(x :num).
            (((?) :(num->bool)->bool)
             (\(y :num).
              ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (r :num))))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (y :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (s :num))))
                  ((((<) :num->num->bool)
                    ((((+) :num->num->num)
                      ((((*) :num->num->num) (p :num)) (y :num)))
                     (s :num)))
                   ((((*) :num->num->num) (q :num)) (x :num))))))
               ((((,) :num->num->num#num) (x :num)) (y :num))))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(num#num->bool)->bool)
        (\(x :num#num).
         ((((==>) :bool->bool->bool)
           ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
            ((GSPEC :(num#num->bool)->num#num->bool)
             (\(v :num#num).
              (((?) :(num->bool)->bool)
               (\(x :num).
                (((?) :(num->bool)->bool)
                 (\(y :num).
                  ((((SETSPEC :num#num->bool->num#num->bool)
                     (v :num#num))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (r :num))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (s :num))))
                      ((((<) :num->num->bool)
                        ((((+) :num->num->num)
                          ((((*) :num->num->num) (q :num)) (x :num)))
                         (r :num)))
                       ((((*) :num->num->num) (p :num)) (y :num))))))
                   ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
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
                        ((((,) :num->num->num#num) (x :num)) (y :num))))
                      ((((,) :num->num->num#num)
                        ((((-) :num->num->num)
                          ((((+) :num->num->num) (r :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (x :num)))
                       ((((-) :num->num->num)
                         ((((+) :num->num->num) (s :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))) (y :num))))))))))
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
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (r :num))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (s :num))))
                       ((((<) :num->num->bool)
                         ((((+) :num->num->num)
                           ((((*) :num->num->num) (p :num)) (y :num)))
                          (s :num)))
                        ((((*) :num->num->num) (q :num)) (x :num))))))
                    ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
           ((((=) :num#num->num#num->bool)
             (((GABS :((num#num->num#num)->bool)->num#num->num#num)
               (\(f :num#num->num#num).
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  (((!) :(num->bool)->bool)
                   (\(y :num).
                    (((GEQ :num#num->num#num->bool)
                      ((f :num#num->num#num)
                       ((((,) :num->num->num#num) (x :num)) (y :num))))
                     ((((,) :num->num->num#num)
                       ((((-) :num->num->num)
                         ((((+) :num->num->num) (r :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))) (x :num)))
                      ((((-) :num->num->num)
                        ((((+) :num->num->num) (s :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (y :num))))))))))
              (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                (\(f :num#num->num#num).
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   (((!) :(num->bool)->bool)
                    (\(y :num).
                     (((GEQ :num#num->num#num->bool)
                       ((f :num#num->num#num)
                        ((((,) :num->num->num#num) (x :num)) (y :num))))
                      ((((,) :num->num->num#num)
                        ((((-) :num->num->num)
                          ((((+) :num->num->num) (r :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (x :num)))
                       ((((-) :num->num->num)
                         ((((+) :num->num->num) (s :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))) (y :num))))))))))
               (x :num#num)))) (x :num#num)))))))
      (((!) :(num#num->bool)->bool)
       (\(y :num#num).
        ((((==>) :bool->bool->bool)
          ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
           ((GSPEC :(num#num->bool)->num#num->bool)
            (\(v :num#num).
             (((?) :(num->bool)->bool)
              (\(x :num).
               (((?) :(num->bool)->bool)
                (\(y :num).
                 ((((SETSPEC :num#num->bool->num#num->bool)
                    (v :num#num))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (r :num))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (y :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (s :num))))
                     ((((<) :num->num->bool)
                       ((((+) :num->num->num)
                         ((((*) :num->num->num) (p :num)) (y :num)))
                        (s :num)))
                      ((((*) :num->num->num) (q :num)) (x :num))))))
                  ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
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
                       ((((,) :num->num->num#num) (x :num)) (y :num))))
                     ((((,) :num->num->num#num)
                       ((((-) :num->num->num)
                         ((((+) :num->num->num) (r :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))) (x :num)))
                      ((((-) :num->num->num)
                        ((((+) :num->num->num) (s :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (y :num))))))))))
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
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (r :num))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (s :num))))
                      ((((<) :num->num->bool)
                        ((((+) :num->num->num)
                          ((((*) :num->num->num) (q :num)) (x :num)))
                         (r :num)))
                       ((((*) :num->num->num) (p :num)) (y :num))))))
                   ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
          ((((=) :num#num->num#num->bool)
            (((GABS :((num#num->num#num)->bool)->num#num->num#num)
              (\(f :num#num->num#num).
               (((!) :(num->bool)->bool)
                (\(x :num).
                 (((!) :(num->bool)->bool)
                  (\(y :num).
                   (((GEQ :num#num->num#num->bool)
                     ((f :num#num->num#num)
                      ((((,) :num->num->num#num) (x :num)) (y :num))))
                    ((((,) :num->num->num#num)
                      ((((-) :num->num->num)
                        ((((+) :num->num->num) (r :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (x :num)))
                     ((((-) :num->num->num)
                       ((((+) :num->num->num) (s :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))) (y :num))))))))))
             (((GABS :((num#num->num#num)->bool)->num#num->num#num)
               (\(f :num#num->num#num).
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  (((!) :(num->bool)->bool)
                   (\(y :num).
                    (((GEQ :num#num->num#num->bool)
                      ((f :num#num->num#num)
                       ((((,) :num->num->num#num) (x :num)) (y :num))))
                     ((((,) :num->num->num#num)
                       ((((-) :num->num->num)
                         ((((+) :num->num->num) (r :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))) (x :num)))
                      ((((-) :num->num->num)
                        ((((+) :num->num->num) (s :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (y :num))))))))))
              (y :num#num)))) (y :num#num)))))))) [84]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [FINITE_SUBCROSS; FINITE_NUMSEG]),7,6,5,4,3,83;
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
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (r :num))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (s :num))))
                       ((((<) :num->num->bool)
                         ((((+) :num->num->num)
                           ((((*) :num->num->num) (q :num)) (x :num)))
                          (r :num)))
                        ((((*) :num->num->num) (p :num)) (y :num))))))
                    ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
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
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (r :num))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (s :num))))
                      ((((<) :num->num->bool)
                        ((((+) :num->num->num)
                          ((((*) :num->num->num) (p :num)) (y :num)))
                         (s :num)))
                       ((((*) :num->num->num) (q :num)) (x :num))))))
                   ((((,) :num->num->num#num) (x :num)) (y :num))))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(num#num->bool)->bool)
            (\(x :num#num).
             ((((==>) :bool->bool->bool)
               ((((IN) :num#num->(num#num->bool)->bool) (x :num#num))
                ((GSPEC :(num#num->bool)->num#num->bool)
                 (\(v :num#num).
                  (((?) :(num->bool)->bool)
                   (\(x :num).
                    (((?) :(num->bool)->bool)
                     (\(y :num).
                      ((((SETSPEC :num#num->bool->num#num->bool)
                         (v :num#num))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((((..) :num->num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (r :num))))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (y :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))) (s :num))))
                          ((((<) :num->num->bool)
                            ((((+) :num->num->num)
                              ((((*) :num->num->num) (q :num))
                               (x :num))) (r :num)))
                           ((((*) :num->num->num) (p :num)) (y :num))))))
                       ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
              ((((/\) :bool->bool->bool)
                ((((IN) :num#num->(num#num->bool)->bool)
                  ((f :num#num->num#num) (x :num#num)))
                 ((GSPEC :(num#num->bool)->num#num->bool)
                  (\(v :num#num).
                   (((?) :(num->bool)->bool)
                    (\(x :num).
                     (((?) :(num->bool)->bool)
                      (\(y :num).
                       ((((SETSPEC :num#num->bool->num#num->bool)
                          (v :num#num))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))) (r :num))))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (y :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (s :num))))
                           ((((<) :num->num->bool)
                             ((((+) :num->num->num)
                               ((((*) :num->num->num) (p :num))
                                (y :num))) (s :num)))
                            ((((*) :num->num->num) (q :num)) (x :num))))))
                        ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
               ((((=) :num#num->num#num->bool)
                 ((g :num#num->num#num)
                  ((f :num#num->num#num) (x :num#num)))) (x :num#num)))))))
          (((!) :(num#num->bool)->bool)
           (\(y :num#num).
            ((((==>) :bool->bool->bool)
              ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
               ((GSPEC :(num#num->bool)->num#num->bool)
                (\(v :num#num).
                 (((?) :(num->bool)->bool)
                  (\(x :num).
                   (((?) :(num->bool)->bool)
                    (\(y :num).
                     ((((SETSPEC :num#num->bool->num#num->bool)
                        (v :num#num))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (r :num))))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (y :num))
                           ((((..) :num->num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (s :num))))
                         ((((<) :num->num->bool)
                           ((((+) :num->num->num)
                             ((((*) :num->num->num) (p :num)) (y :num)))
                            (s :num)))
                          ((((*) :num->num->num) (q :num)) (x :num))))))
                      ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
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
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((((..) :num->num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (r :num))))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (y :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))) (s :num))))
                          ((((<) :num->num->bool)
                            ((((+) :num->num->num)
                              ((((*) :num->num->num) (q :num))
                               (x :num))) (r :num)))
                           ((((*) :num->num->num) (p :num)) (y :num))))))
                       ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
              ((((=) :num#num->num#num->bool)
                ((f :num#num->num#num)
                 ((g :num#num->num#num) (y :num#num)))) (y :num#num)))))))))))) [85]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (EXISTS_TAC (parse_term "\\(x,y). (r + 1) - x,(s + 1) - y"))),7,6,5,4,3,84;
    (CARD:(num#num->bool)->num)
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (q:num) * (x:num) + (r:num) < (p:num) * (y:num)} =
    (CARD:(num#num->bool)->num)
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (p:num) * (y:num) + (s:num) < (q:num) * (x:num)} [86]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC BIJECTIONS_CARD_EQ),7,6,5,4,3,85;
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
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (r :num))))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (y :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (s :num))))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool)
                        ((((*) :num->num->num) (q :num)) (x :num)))
                       ((((*) :num->num->num) (p :num)) (y :num))))
                     ((((<=) :num->num->bool)
                       ((((*) :num->num->num) (p :num)) (y :num)))
                      ((((+) :num->num->num)
                        ((((*) :num->num->num) (q :num)) (x :num)))
                       (r :num)))))))
                 ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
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
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (r :num))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (y :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (s :num))))
                     ((((<) :num->num->bool)
                       ((((+) :num->num->num)
                         ((((*) :num->num->num) (q :num)) (x :num)))
                        (r :num)))
                      ((((*) :num->num->num) (p :num)) (y :num))))))
                  ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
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
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (r :num))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (s :num))))
                      ((((<) :num->num->bool)
                        ((((+) :num->num->num)
                          ((((*) :num->num->num) (p :num)) (y :num)))
                         (s :num)))
                       ((((*) :num->num->num) (q :num)) (x :num))))))
                   ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
           ((GSPEC :(num#num->bool)->num#num->bool)
            (\(v :num#num).
             (((?) :(num->bool)->bool)
              (\(x :num).
               (((?) :(num->bool)->bool)
                (\(y :num).
                 ((((SETSPEC :num#num->bool->num#num->bool)
                    (v :num#num))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (r :num))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (y :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (s :num))))
                     ((((/\) :bool->bool->bool)
                       ((((<) :num->num->bool)
                         ((((*) :num->num->num) (p :num)) (y :num)))
                        ((((*) :num->num->num) (q :num)) (x :num))))
                      ((((<=) :num->num->bool)
                        ((((*) :num->num->num) (q :num)) (x :num)))
                       ((((+) :num->num->num)
                         ((((*) :num->num->num) (p :num)) (y :num)))
                        (s :num)))))))
                  ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))))
       ((((CROSS) :(num->bool)->(num->bool)->num#num->bool)
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (r :num)))
        ((((..) :num->num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (s :num)))))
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
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (r :num))))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (y :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (s :num))))
                    ((((/\) :bool->bool->bool)
                      ((((<) :num->num->bool)
                        ((((*) :num->num->num) (q :num)) (x :num)))
                       ((((*) :num->num->num) (p :num)) (y :num))))
                     ((((<=) :num->num->bool)
                       ((((*) :num->num->num) (p :num)) (y :num)))
                      ((((+) :num->num->num)
                        ((((*) :num->num->num) (q :num)) (x :num)))
                       (r :num)))))))
                 ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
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
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (r :num))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (y :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (s :num))))
                     ((((<) :num->num->bool)
                       ((((+) :num->num->num)
                         ((((*) :num->num->num) (q :num)) (x :num)))
                        (r :num)))
                      ((((*) :num->num->num) (p :num)) (y :num))))))
                  ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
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
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (r :num))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (s :num))))
                      ((((<) :num->num->bool)
                        ((((+) :num->num->num)
                          ((((*) :num->num->num) (p :num)) (y :num)))
                         (s :num)))
                       ((((*) :num->num->num) (q :num)) (x :num))))))
                   ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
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
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (r :num))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (s :num))))
                       ((((/\) :bool->bool->bool)
                         ((((<) :num->num->bool)
                           ((((*) :num->num->num) (p :num)) (y :num)))
                          ((((*) :num->num->num) (q :num)) (x :num))))
                        ((((<=) :num->num->bool)
                          ((((*) :num->num->num) (q :num)) (x :num)))
                         ((((+) :num->num->num)
                           ((((*) :num->num->num) (p :num)) (y :num)))
                          (s :num)))))))
                    ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
            (NIL :(num#num->bool)list)))))))
      ((((=) :num->num->bool)
        ((CARD :(num#num->bool)->num)
         ((GSPEC :(num#num->bool)->num#num->bool)
          (\(v :num#num).
           (((?) :(num->bool)->bool)
            (\(x :num).
             (((?) :(num->bool)->bool)
              (\(y :num).
               ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (r :num))))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (y :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (s :num))))
                   ((((<) :num->num->bool)
                     ((((+) :num->num->num)
                       ((((*) :num->num->num) (q :num)) (x :num)))
                      (r :num)))
                    ((((*) :num->num->num) (p :num)) (y :num))))))
                ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
       ((CARD :(num#num->bool)->num)
        ((GSPEC :(num#num->bool)->num#num->bool)
         (\(v :num#num).
          (((?) :(num->bool)->bool)
           (\(x :num).
            (((?) :(num->bool)->bool)
             (\(y :num).
              ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (r :num))))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (y :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (s :num))))
                  ((((<) :num->num->bool)
                    ((((+) :num->num->num)
                      ((((*) :num->num->num) (p :num)) (y :num)))
                     (s :num)))
                   ((((*) :num->num->num) (q :num)) (x :num))))))
               ((((,) :num->num->num#num) (x :num)) (y :num))))))))))))) [87]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),7,6,5,4,3,35,37,86;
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
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (r :num))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (s :num))))
                      ((((/\) :bool->bool->bool)
                        ((((<) :num->num->bool)
                          ((((*) :num->num->num) (q :num)) (x :num)))
                         ((((*) :num->num->num) (p :num)) (y :num))))
                       ((((<=) :num->num->bool)
                         ((((*) :num->num->num) (p :num)) (y :num)))
                        ((((+) :num->num->num)
                          ((((*) :num->num->num) (q :num)) (x :num)))
                         (r :num)))))))
                   ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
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
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (r :num))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (s :num))))
                       ((((<) :num->num->bool)
                         ((((+) :num->num->num)
                           ((((*) :num->num->num) (q :num)) (x :num)))
                          (r :num)))
                        ((((*) :num->num->num) (p :num)) (y :num))))))
                    ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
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
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (r :num))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (s :num))))
                       ((((/\) :bool->bool->bool)
                         ((((<) :num->num->bool)
                           ((((*) :num->num->num) (p :num)) (y :num)))
                          ((((*) :num->num->num) (q :num)) (x :num))))
                        ((((<=) :num->num->bool)
                          ((((*) :num->num->num) (q :num)) (x :num)))
                         ((((+) :num->num->num)
                           ((((*) :num->num->num) (p :num)) (y :num)))
                          (s :num)))))))
                    ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))))
         ((((CROSS) :(num->bool)->(num->bool)->num#num->bool)
           ((((..) :num->num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (r :num)))
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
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
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (r :num))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (s :num))))
                      ((((/\) :bool->bool->bool)
                        ((((<) :num->num->bool)
                          ((((*) :num->num->num) (q :num)) (x :num)))
                         ((((*) :num->num->num) (p :num)) (y :num))))
                       ((((<=) :num->num->bool)
                         ((((*) :num->num->num) (p :num)) (y :num)))
                        ((((+) :num->num->num)
                          ((((*) :num->num->num) (q :num)) (x :num)))
                         (r :num)))))))
                   ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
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
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (r :num))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (s :num))))
                       ((((<) :num->num->bool)
                         ((((+) :num->num->num)
                           ((((*) :num->num->num) (q :num)) (x :num)))
                          (r :num)))
                        ((((*) :num->num->num) (p :num)) (y :num))))))
                    ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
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
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (r :num))))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (y :num))
                           ((((..) :num->num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (s :num))))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool)
                             ((((*) :num->num->num) (p :num)) (y :num)))
                            ((((*) :num->num->num) (q :num)) (x :num))))
                          ((((<=) :num->num->bool)
                            ((((*) :num->num->num) (q :num)) (x :num)))
                           ((((+) :num->num->num)
                             ((((*) :num->num->num) (p :num)) (y :num)))
                            (s :num)))))))
                      ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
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
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (r :num))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (y :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (s :num))))
                     ((((<) :num->num->bool)
                       ((((+) :num->num->num)
                         ((((*) :num->num->num) (q :num)) (x :num)))
                        (r :num)))
                      ((((*) :num->num->num) (p :num)) (y :num))))))
                  ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))
         ((CARD :(num#num->bool)->num) (c :num#num->bool))))))) [88]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "{x,y | x IN 1..r /\\ y IN 1..s /\\ p * y + s < q * x}")),7,6,5,4,3,87;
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
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (r :num))))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (y :num))
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (s :num))))
                        ((((/\) :bool->bool->bool)
                          ((((<) :num->num->bool)
                            ((((*) :num->num->num) (q :num)) (x :num)))
                           ((((*) :num->num->num) (p :num)) (y :num))))
                         ((((<=) :num->num->bool)
                           ((((*) :num->num->num) (p :num)) (y :num)))
                          ((((+) :num->num->num)
                            ((((*) :num->num->num) (q :num)) (x :num)))
                           (r :num)))))))
                     ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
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
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (r :num))))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (y :num))
                           ((((..) :num->num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (s :num))))
                         ((((/\) :bool->bool->bool)
                           ((((<) :num->num->bool)
                             ((((*) :num->num->num) (p :num)) (y :num)))
                            ((((*) :num->num->num) (q :num)) (x :num))))
                          ((((<=) :num->num->bool)
                            ((((*) :num->num->num) (q :num)) (x :num)))
                           ((((+) :num->num->num)
                             ((((*) :num->num->num) (p :num)) (y :num)))
                            (s :num)))))))
                      ((((,) :num->num->num#num) (x :num)) (y :num)))))))))))))
           ((((CROSS) :(num->bool)->(num->bool)->num#num->bool)
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (r :num)))
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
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
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (r :num))))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (y :num))
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (s :num))))
                        ((((/\) :bool->bool->bool)
                          ((((<) :num->num->bool)
                            ((((*) :num->num->num) (q :num)) (x :num)))
                           ((((*) :num->num->num) (p :num)) (y :num))))
                         ((((<=) :num->num->bool)
                           ((((*) :num->num->num) (p :num)) (y :num)))
                          ((((+) :num->num->num)
                            ((((*) :num->num->num) (q :num)) (x :num)))
                           (r :num)))))))
                     ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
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
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))) (r :num))))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (y :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (s :num))))
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool)
                               ((((*) :num->num->num) (p :num))
                                (y :num)))
                              ((((*) :num->num->num) (q :num))
                               (x :num))))
                            ((((<=) :num->num->bool)
                              ((((*) :num->num->num) (q :num))
                               (x :num)))
                             ((((+) :num->num->num)
                               ((((*) :num->num->num) (p :num))
                                (y :num))) (s :num)))))))
                        ((((,) :num->num->num#num) (x :num)) (y :num))))))))))
                (NIL :(num#num->bool)list)))))))
          ((((=) :num->num->bool)
            ((CARD :(num#num->bool)->num) (b :num#num->bool)))
           ((CARD :(num#num->bool)->num) (c :num#num->bool))))))))) [89]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "{x,y | x IN 1..r /\\ y IN 1..s /\\ q * x + r < p * y}")),7,6,5,4,3,88;
    ((EVEN:num->bool)
     ((CARD:(num#num->bool)->num)
     {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                        (y:num) IN 1..(s:num) /\
                        (q:num) * (x:num) < (p:num) * (y:num) /\
                        (p:num) * (y:num) <=
                        (q:num) * (x:num) + (r:num)}) =
     (EVEN:num->bool)
     ((CARD:(num#num->bool)->num)
     {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                        (y:num) IN 1..(s:num) /\
                        (p:num) * (y:num) < (q:num) * (x:num) /\
                        (q:num) * (x:num) <=
                        (p:num) * (y:num) + (s:num)})) =
    ~((ODD:num->bool) (r:num) /\ (ODD:num->bool) (s:num)) [90]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RECIPROCITY_SET_LEMMA),7,6,5,4,3,89;
    ((p:num) is_quadratic_residue
     (num_mod:num->num->num->bool) (q:num)) =
    (EVEN:num->bool)
    ((CARD:(num#num->bool)->num)
    {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                       (y:num) IN 1..(s:num) /\
                       (p:num) * (y:num) < (q:num) * (x:num) /\
                       (q:num) * (x:num) <= (p:num) * (y:num) + (s:num)})
    ==> ((q:num) is_quadratic_residue
         (num_mod:num->num->num->bool) (p:num)) =
        (EVEN:num->bool)
        ((CARD:(num#num->bool)->num)
        {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                           (y:num) IN 1..(s:num) /\
                           (q:num) * (x:num) < (p:num) * (y:num) /\
                           (p:num) * (y:num) <=
                           (q:num) * (x:num) + (r:num)})
    ==> (((q:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (p:num)) =
         ((p:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (q:num))) =
        ~((ODD:num->bool) (r:num) /\ (ODD:num->bool) (s:num)) [91]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN SUBST1_TAC)),7,6,5,4,3,90;
    ((prime:num->bool) (p:num) /\
     (prime:num->bool) (q:num) /\
     (num_coprime:num#num->bool) ((p:num),(q:num)) /\
     2 * (r:num) + 1 = (p:num) /\
     2 * (s:num) + 1 = (q:num)
     ==> ((p:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (q:num)) =
         (EVEN:num->bool)
         ((CARD:(num#num->bool)->num)
         {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                            (y:num) IN 1..(s:num) /\
                            (p:num) * (y:num) < (q:num) * (x:num) /\
                            (q:num) * (x:num) <=
                            (p:num) * (y:num) + (s:num)}))
    ==> ((prime:num->bool) (p:num) /\
         (prime:num->bool) (q:num) /\
         (num_coprime:num#num->bool) ((p:num),(q:num)) /\
         2 * (r:num) + 1 = (p:num) /\
         2 * (s:num) + 1 = (q:num)
         ==> ((q:num) is_quadratic_residue
              (num_mod:num->num->num->bool) (p:num)) =
             (EVEN:num->bool)
             ((CARD:(num#num->bool)->num)
             {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                                (y:num) IN 1..(s:num) /\
                                (q:num) * (x:num) < (p:num) * (y:num) /\
                                (p:num) * (y:num) <=
                                (q:num) * (x:num) + (r:num)}))
    ==> (((q:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (p:num)) =
         ((p:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (q:num))) =
        ~((ODD:num->bool) (r:num) /\ (ODD:num->bool) (s:num)) [92]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,3,91;
    ((prime:num->bool) (p:num) /\
     (prime:num->bool) (q:num) /\
     (num_coprime:num#num->bool) ((p:num),(q:num)) /\
     2 * (r:num) + 1 = (p:num) /\
     2 * (s:num) + 1 = (q:num)
     ==> ((q:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (p:num)) =
         (EVEN:num->bool)
         ((CARD:(num#num->bool)->num)
         {(x:num),(y:num) | (x:num) IN 1..(r:num) /\
                            (y:num) IN 1..(s:num) /\
                            (q:num) * (x:num) < (p:num) * (y:num) /\
                            (p:num) * (y:num) <=
                            (q:num) * (x:num) + (r:num)}))
    ==> (((q:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (p:num)) =
         ((p:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (q:num))) =
        ~((ODD:num->bool) (r:num) /\ (ODD:num->bool) (s:num)) [93] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "p:num";
     parse_term "q:num";
     parse_term "r:num";
     parse_term "s:num"] GAUSS_LEMMA_SYM')),7,6,5,4,3,92;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "p:num";
     parse_term "q:num";
     parse_term "r:num";
     parse_term "s:num"] GAUSS_LEMMA_SYM)),7,6,5,4,3,93;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* In terms of the Legendre symbol.                                          *)
(* ------------------------------------------------------------------------- *)

let RECIPROCITY_LEGENDRE = Miz3_inline.prove
 (`!p q. prime p /\ prime q /\ ODD p /\ ODD q /\ ~(p = q)
         ==> legendre(p,q) * legendre(q,p) =
             --(&1) pow ((p - 1) DIV 2 * (q - 1) DIV 2)`,
  ("@binding:100/reciprocity.ml:706:4:RECIPROCITY_LEGENDRE:0", {miz|!(p:num) (q:num).
    (prime:num->bool) (p:num) /\
    (prime:num->bool) (q:num) /\
    (ODD:num->bool) (p:num) /\
    (ODD:num->bool) (q:num) /\
    ~((p:num) = (q:num))
    ==> (int_mul:int->int->int)
        ((legendre:num#num->int) ((p:num),(q:num)))
        ((legendre:num#num->int) ((q:num),(p:num))) =
        (int_pow:int->num->int)
        ((int_neg:int->int) ((int_of_num:num->int)1))
        (((p:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [1]
proof
  !(p:num) (q:num).
      ~((p:num) = (q:num))
      ==> (ODD:num->bool) (q:num)
      ==> (ODD:num->bool) (p:num)
      ==> (prime:num->bool) (q:num)
      ==> (prime:num->bool) (p:num)
      ==> (int_mul:int->int->int)
          ((legendre:num#num->int) ((p:num),(q:num)))
          ((legendre:num#num->int) ((q:num),(p:num))) =
          (int_pow:int->num->int)
          ((int_neg:int->int) ((int_of_num:num->int)1))
          (((p:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [2]
  proof
    let p q be num;
    assume ~((p:num) = (q:num)) [3];
    assume (ODD:num->bool) (q:num) [4];
    assume (ODD:num->bool) (p:num) [5];
    assume (prime:num->bool) (q:num) [6];
    assume (prime:num->bool) (p:num) [7];
    !(r:num) (s:num).
        (p:num) = (SUC:num->num) (2 * (r:num))
        ==> (q:num) = (SUC:num->num) (2 * (s:num))
        ==> (int_mul:int->int->int)
            ((legendre:num#num->int) ((p:num),(q:num)))
            ((legendre:num#num->int) ((q:num),(p:num))) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            (((p:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [8]
    proof
      let r s be num;
      2 * (s:num) + 1 = (q:num)
      ==> 2 * (r:num) + 1 = (p:num)
      ==> (int_mul:int->int->int)
          ((legendre:num#num->int) (2 * (r:num) + 1,2 * (s:num) + 1))
          ((legendre:num#num->int) (2 * (s:num) + 1,2 * (r:num) + 1)) =
          (int_pow:int->num->int)
          ((int_neg:int->int) ((int_of_num:num->int)1))
          (((2 * (r:num) + 1) - 1) DIV 2 *
           ((2 * (s:num) + 1) - 1) DIV 2) [9]
      proof
        assume 2 * (s:num) + 1 = (q:num) [10];
        assume 2 * (r:num) + 1 = (p:num) [11];
        (EVEN:num->bool) (s:num)
        ==> (EVEN:num->bool) (r:num)
        ==> (((q:num) is_quadratic_residue
              (num_mod:num->num->num->bool) (p:num)) =
             ((p:num) is_quadratic_residue
              (num_mod:num->num->num->bool) (q:num))) =
            ((EVEN:num->bool) (r:num) \/ (EVEN:num->bool) (s:num))
        ==> (int_mul:int->int->int)
            (if (p:num) is_quadratic_residue
                (num_mod:num->num->num->bool) (q:num)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1))
            (if (q:num) is_quadratic_residue
                (num_mod:num->num->num->bool) (p:num)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1)) =
            (if (EVEN:num->bool) (r:num) \/ (EVEN:num->bool) (s:num)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1)) [12]
        proof
          assume (EVEN:num->bool) (s:num) [13];
          assume (EVEN:num->bool) (r:num) [14];
          (p:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (q:num)
          ==> (int_mul:int->int->int)
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1))
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1)) =
              (int_of_num:num->int)1 [15]
          proof
            assume (p:num) is_quadratic_residue
                   (num_mod:num->num->num->bool) (q:num) [16];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG; INT_MUL_LID]),7,6,3,11,10,14,13,16;
          ~((p:num) is_quadratic_residue
            (num_mod:num->num->num->bool) (q:num))
          ==> (int_mul:int->int->int)
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1))
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1)) =
              (int_of_num:num->int)1 [17]
          proof
            assume ~((p:num) is_quadratic_residue
                     (num_mod:num->num->num->bool) (q:num)) [18];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG; INT_MUL_LID]),7,6,3,11,10,14,13,18;
          (int_mul:int->int->int)
          (if (p:num) is_quadratic_residue
              (num_mod:num->num->num->bool) (q:num)
           then (int_of_num:num->int)1
           else (int_neg:int->int) ((int_of_num:num->int)1))
          (if (p:num) is_quadratic_residue
              (num_mod:num->num->num->bool) (q:num)
           then (int_of_num:num->int)1
           else (int_neg:int->int) ((int_of_num:num->int)1)) =
          (int_of_num:num->int)1 [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p is_quadratic_residue (mod q)")),7,6,3,11,10,14,13,15,17;
          ((q:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (p:num)) =
          ((p:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (q:num))
          ==> (int_mul:int->int->int)
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1))
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1)) =
              (int_of_num:num->int)1 [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),7,6,3,11,10,14,13,19;
          ((q:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (p:num)) =
          ((p:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (q:num))
          ==> (int_mul:int->int->int)
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1))
              (if (q:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (p:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1)) =
              (int_of_num:num->int)1 [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [TAUT (parse_term "~(a <=> b) <=> (a <=> ~b)")]),7,6,3,11,10,14,13,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,3,11,10,14,13,21;
        ~(EVEN:num->bool) (s:num)
        ==> (EVEN:num->bool) (r:num)
        ==> (((q:num) is_quadratic_residue
              (num_mod:num->num->num->bool) (p:num)) =
             ((p:num) is_quadratic_residue
              (num_mod:num->num->num->bool) (q:num))) =
            ((EVEN:num->bool) (r:num) \/ (EVEN:num->bool) (s:num))
        ==> (int_mul:int->int->int)
            (if (p:num) is_quadratic_residue
                (num_mod:num->num->num->bool) (q:num)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1))
            (if (q:num) is_quadratic_residue
                (num_mod:num->num->num->bool) (p:num)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1)) =
            (if (EVEN:num->bool) (r:num) \/ (EVEN:num->bool) (s:num)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1)) [22]
        proof
          assume ~(EVEN:num->bool) (s:num) [23];
          assume (EVEN:num->bool) (r:num) [24];
          (p:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (q:num)
          ==> (int_mul:int->int->int)
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1))
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1)) =
              (int_of_num:num->int)1 [25]
          proof
            assume (p:num) is_quadratic_residue
                   (num_mod:num->num->num->bool) (q:num) [26];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG; INT_MUL_LID]),7,6,3,11,10,24,23,26;
          ~((p:num) is_quadratic_residue
            (num_mod:num->num->num->bool) (q:num))
          ==> (int_mul:int->int->int)
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1))
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1)) =
              (int_of_num:num->int)1 [27]
          proof
            assume ~((p:num) is_quadratic_residue
                     (num_mod:num->num->num->bool) (q:num)) [28];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG; INT_MUL_LID]),7,6,3,11,10,24,23,28;
          (int_mul:int->int->int)
          (if (p:num) is_quadratic_residue
              (num_mod:num->num->num->bool) (q:num)
           then (int_of_num:num->int)1
           else (int_neg:int->int) ((int_of_num:num->int)1))
          (if (p:num) is_quadratic_residue
              (num_mod:num->num->num->bool) (q:num)
           then (int_of_num:num->int)1
           else (int_neg:int->int) ((int_of_num:num->int)1)) =
          (int_of_num:num->int)1 [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p is_quadratic_residue (mod q)")),7,6,3,11,10,24,23,25,27;
          ((q:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (p:num)) =
          ((p:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (q:num))
          ==> (int_mul:int->int->int)
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1))
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1)) =
              (int_of_num:num->int)1 [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),7,6,3,11,10,24,23,29;
          ((q:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (p:num)) =
          ((p:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (q:num))
          ==> (int_mul:int->int->int)
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1))
              (if (q:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (p:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1)) =
              (int_of_num:num->int)1 [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [TAUT (parse_term "~(a <=> b) <=> (a <=> ~b)")]),7,6,3,11,10,24,23,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,3,11,10,24,23,31;
        (EVEN:num->bool) (s:num)
        ==> ~(EVEN:num->bool) (r:num)
        ==> (((q:num) is_quadratic_residue
              (num_mod:num->num->num->bool) (p:num)) =
             ((p:num) is_quadratic_residue
              (num_mod:num->num->num->bool) (q:num))) =
            ((EVEN:num->bool) (r:num) \/ (EVEN:num->bool) (s:num))
        ==> (int_mul:int->int->int)
            (if (p:num) is_quadratic_residue
                (num_mod:num->num->num->bool) (q:num)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1))
            (if (q:num) is_quadratic_residue
                (num_mod:num->num->num->bool) (p:num)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1)) =
            (if (EVEN:num->bool) (r:num) \/ (EVEN:num->bool) (s:num)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1)) [32]
        proof
          assume (EVEN:num->bool) (s:num) [33];
          assume ~(EVEN:num->bool) (r:num) [34];
          (p:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (q:num)
          ==> (int_mul:int->int->int)
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1))
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1)) =
              (int_of_num:num->int)1 [35]
          proof
            assume (p:num) is_quadratic_residue
                   (num_mod:num->num->num->bool) (q:num) [36];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG; INT_MUL_LID]),7,6,3,11,10,34,33,36;
          ~((p:num) is_quadratic_residue
            (num_mod:num->num->num->bool) (q:num))
          ==> (int_mul:int->int->int)
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1))
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1)) =
              (int_of_num:num->int)1 [37]
          proof
            assume ~((p:num) is_quadratic_residue
                     (num_mod:num->num->num->bool) (q:num)) [38];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG; INT_MUL_LID]),7,6,3,11,10,34,33,38;
          (int_mul:int->int->int)
          (if (p:num) is_quadratic_residue
              (num_mod:num->num->num->bool) (q:num)
           then (int_of_num:num->int)1
           else (int_neg:int->int) ((int_of_num:num->int)1))
          (if (p:num) is_quadratic_residue
              (num_mod:num->num->num->bool) (q:num)
           then (int_of_num:num->int)1
           else (int_neg:int->int) ((int_of_num:num->int)1)) =
          (int_of_num:num->int)1 [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p is_quadratic_residue (mod q)")),7,6,3,11,10,34,33,35,37;
          ((q:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (p:num)) =
          ((p:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (q:num))
          ==> (int_mul:int->int->int)
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1))
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1)) =
              (int_of_num:num->int)1 [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),7,6,3,11,10,34,33,39;
          ((q:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (p:num)) =
          ((p:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (q:num))
          ==> (int_mul:int->int->int)
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1))
              (if (q:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (p:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1)) =
              (int_of_num:num->int)1 [41]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [TAUT (parse_term "~(a <=> b) <=> (a <=> ~b)")]),7,6,3,11,10,34,33,40;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,3,11,10,34,33,41;
        ~(EVEN:num->bool) (s:num)
        ==> ~(EVEN:num->bool) (r:num)
        ==> (((q:num) is_quadratic_residue
              (num_mod:num->num->num->bool) (p:num)) =
             ((p:num) is_quadratic_residue
              (num_mod:num->num->num->bool) (q:num))) =
            ((EVEN:num->bool) (r:num) \/ (EVEN:num->bool) (s:num))
        ==> (int_mul:int->int->int)
            (if (p:num) is_quadratic_residue
                (num_mod:num->num->num->bool) (q:num)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1))
            (if (q:num) is_quadratic_residue
                (num_mod:num->num->num->bool) (p:num)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1)) =
            (if (EVEN:num->bool) (r:num) \/ (EVEN:num->bool) (s:num)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1)) [42]
        proof
          assume ~(EVEN:num->bool) (s:num) [43];
          assume ~(EVEN:num->bool) (r:num) [44];
          (p:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (q:num)
          ==> (int_mul:int->int->int)
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1))
              (if ~((p:num) is_quadratic_residue
                    (num_mod:num->num->num->bool) (q:num))
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1)) =
              (int_neg:int->int) ((int_of_num:num->int)1) [45]
          proof
            assume (p:num) is_quadratic_residue
                   (num_mod:num->num->num->bool) (q:num) [46];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG; INT_MUL_LID]),7,6,3,11,10,44,43,46;
          ~((p:num) is_quadratic_residue
            (num_mod:num->num->num->bool) (q:num))
          ==> (int_mul:int->int->int)
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1))
              (if ~((p:num) is_quadratic_residue
                    (num_mod:num->num->num->bool) (q:num))
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1)) =
              (int_neg:int->int) ((int_of_num:num->int)1) [47]
          proof
            assume ~((p:num) is_quadratic_residue
                     (num_mod:num->num->num->bool) (q:num)) [48];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG; INT_MUL_LID]),7,6,3,11,10,44,43,48;
          (int_mul:int->int->int)
          (if (p:num) is_quadratic_residue
              (num_mod:num->num->num->bool) (q:num)
           then (int_of_num:num->int)1
           else (int_neg:int->int) ((int_of_num:num->int)1))
          (if ~((p:num) is_quadratic_residue
                (num_mod:num->num->num->bool) (q:num))
           then (int_of_num:num->int)1
           else (int_neg:int->int) ((int_of_num:num->int)1)) =
          (int_neg:int->int) ((int_of_num:num->int)1) [49]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p is_quadratic_residue (mod q)")),7,6,3,11,10,44,43,45,47;
          ((q:num) is_quadratic_residue
           (num_mod:num->num->num->bool) (p:num)) =
          ~((p:num) is_quadratic_residue
            (num_mod:num->num->num->bool) (q:num))
          ==> (int_mul:int->int->int)
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1))
              (if ~((p:num) is_quadratic_residue
                    (num_mod:num->num->num->bool) (q:num))
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1)) =
              (int_neg:int->int) ((int_of_num:num->int)1) [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),7,6,3,11,10,44,43,49;
          ~(((q:num) is_quadratic_residue
             (num_mod:num->num->num->bool) (p:num)) =
            ((p:num) is_quadratic_residue
             (num_mod:num->num->num->bool) (q:num)))
          ==> (int_mul:int->int->int)
              (if (p:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (q:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1))
              (if (q:num) is_quadratic_residue
                  (num_mod:num->num->num->bool) (p:num)
               then (int_of_num:num->int)1
               else (int_neg:int->int) ((int_of_num:num->int)1)) =
              (int_neg:int->int) ((int_of_num:num->int)1) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [TAUT (parse_term "~(a <=> b) <=> (a <=> ~b)")]),7,6,3,11,10,44,43,50;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,3,11,10,44,43,51;
        (((q:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (p:num)) =
         ((p:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (q:num))) =
        ((EVEN:num->bool) (r:num) \/ (EVEN:num->bool) (s:num))
        ==> (int_mul:int->int->int)
            (if (p:num) is_quadratic_residue
                (num_mod:num->num->num->bool) (q:num)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1))
            (if (q:num) is_quadratic_residue
                (num_mod:num->num->num->bool) (p:num)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1)) =
            (if (EVEN:num->bool) (r:num) \/ (EVEN:num->bool) (s:num)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1)) [52]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "EVEN r"; parse_term "EVEN s"]),7,6,3,11,10,12,22,32,42;
        (((q:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (p:num)) =
         ((p:num) is_quadratic_residue
          (num_mod:num->num->num->bool) (q:num))) =
        ~((ODD:num->bool) (r:num) /\ (ODD:num->bool) (s:num))
        ==> (int_mul:int->int->int)
            (if (p:num) is_quadratic_residue
                (num_mod:num->num->num->bool) (q:num)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1))
            (if (q:num) is_quadratic_residue
                (num_mod:num->num->num->bool) (p:num)
             then (int_of_num:num->int)1
             else (int_neg:int->int) ((int_of_num:num->int)1)) =
            (if (EVEN:num->bool) (r:num) \/ (EVEN:num->bool) (s:num)
             then (int_pow:int->num->int) ((int_of_num:num->int)1)
                  ((r:num) * (s:num))
             else (int_neg:int->int)
                  ((int_pow:int->num->int) ((int_of_num:num->int)1)
                  ((r:num) * (s:num)))) [53]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [DE_MORGAN_THM; NOT_ODD; INT_POW_ONE]),7,6,3,11,10,52;
        ((prime:num->bool) (p:num) /\
         (prime:num->bool) (q:num) /\
         (num_coprime:num#num->bool) ((p:num),(q:num)) /\
         2 * (r:num) + 1 = (p:num) /\
         2 * (s:num) + 1 = (q:num)
         ==> (((q:num) is_quadratic_residue
               (num_mod:num->num->num->bool) (p:num)) =
              ((p:num) is_quadratic_residue
               (num_mod:num->num->num->bool) (q:num))) =
             ~((ODD:num->bool) (r:num) /\ (ODD:num->bool) (s:num)))
        ==> (int_mul:int->int->int)
            ((legendre:num#num->int) (2 * (r:num) + 1,2 * (s:num) + 1))
            ((legendre:num#num->int) (2 * (s:num) + 1,2 * (r:num) + 1)) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            ((r:num) * (s:num)) [54]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DISTINCT_PRIME_COPRIME; INT_POW_NEG; EVEN_MULT; legendre]),7,6,3,11,10,53;
        (int_mul:int->int->int)
        ((legendre:num#num->int) (2 * (r:num) + 1,2 * (s:num) + 1))
        ((legendre:num#num->int) (2 * (s:num) + 1,2 * (r:num) + 1)) =
        (int_pow:int->num->int)
        ((int_neg:int->int) ((int_of_num:num->int)1))
        ((r:num) * (s:num)) [55] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "p:num";
     parse_term "q:num";
     parse_term "r:num";
     parse_term "s:num"] RECIPROCITY_SIMPLE)),7,6,3,11,10,54;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "((2 * s + 1) - 1) DIV 2 = s")]),7,6,3,11,10,55;
      (p:num) = 2 * (r:num) + 1
      ==> (q:num) = 2 * (s:num) + 1
      ==> (int_mul:int->int->int)
          ((legendre:num#num->int) ((p:num),(q:num)))
          ((legendre:num#num->int) ((q:num),(p:num))) =
          (int_pow:int->num->int)
          ((int_neg:int->int) ((int_of_num:num->int)1))
          (((p:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [56]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (DISCH_THEN (fun th -> then_ (SUBST1_TAC th) (ASSUME_TAC (SYM th))))),7,6,3,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD1]),7,6,3,56;
    !(m:num) (m':num).
        (p:num) = (SUC:num->num) (2 * (m:num))
        ==> (q:num) = (SUC:num->num) (2 * (m':num))
        ==> (int_mul:int->int->int)
            ((legendre:num#num->int) ((p:num),(q:num)))
            ((legendre:num#num->int) ((q:num),(p:num))) =
            (int_pow:int->num->int)
            ((int_neg:int->int) ((int_of_num:num->int)1))
            (((p:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [57]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "r:num"; parse_term "s:num"]),7,6,3,8;
    (ODD:num->bool) (p:num)
    ==> (ODD:num->bool) (q:num)
    ==> (int_mul:int->int->int)
        ((legendre:num#num->int) ((p:num),(q:num)))
        ((legendre:num#num->int) ((q:num),(p:num))) =
        (int_pow:int->num->int)
        ((int_neg:int->int) ((int_of_num:num->int)1))
        (((p:num) - 1) DIV 2 * ((q:num) - 1) DIV 2) [58]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ODD_EXISTS; LEFT_IMP_EXISTS_THM; RIGHT_IMP_FORALL_THM]),7,6,3,57;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC [parse_term "ODD q"; parse_term "ODD p"]),7,6,5,4,3,58;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

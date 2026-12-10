(* ========================================================================= *)
(* #22: non-denumerability of continuum (= uncountability of the reals).     *)
(* ========================================================================= *)

needs "Library/card.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Definition of countability.                                               *)
(* ------------------------------------------------------------------------- *)

let countable = new_definition
  `countable s <=> s <=_c (UNIV:num->bool)`;;

(* ------------------------------------------------------------------------- *)
(* Set of repeating digits and its countability.                             *)
(* ------------------------------------------------------------------------- *)

let repeating = new_definition
 `repeating = {s:num->bool | ?n. !m. m >= n ==> s m}`;;

let BINARY_BOUND = Miz3_inline.prove
(`!n. nsum(0..n) (\i. if b(i) then 2 EXP i else 0) < 2 EXP (n + 1)`,
  ("@binding:100/realsuncountable.ml:23:4:BINARY_BOUND:0", {miz|parameter b be num->bool;
!(n:num).
    (nsum:(num->bool)->(num->num)->num) (0..(n:num))
    (\(i:num). if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) <
    2 EXP ((n:num) + 1) [1]
proof
  (b:num->bool) 0 ==> 2 EXP 0 < 2 EXP (0 + 1) [2]
  proof
    assume (b:num->bool) 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ARITH]),3;
  ~(b:num->bool) 0 ==> 0 < 2 EXP (0 + 1) [4]
  proof
    assume ~(b:num->bool) 0 [5];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ARITH]),5;
  (if (b:num->bool) 0 then 2 EXP 0 else 0) < 2 EXP (0 + 1) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
  (nsum:(num->bool)->(num->num)->num) (0..0)
  (\(i:num). if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) <
  2 EXP (0 + 1) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),6;
  !(n:num).
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(i:num). if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) <
      2 EXP ((n:num) + 1)
      ==> (nsum:(num->bool)->(num->num)->num)
          (0..(SUC:num->num) (n:num))
          (\(i:num).
               if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) <
          2 EXP ((SUC:num->num) (n:num) + 1) [8]
  proof
    let n be num;
    assume (nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) <
           2 EXP ((n:num) + 1) [9];
    (nsum:(num->bool)->(num->num)->num) (0..(n:num))
    (\(i:num). if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) <
    2 EXP (n:num) * 2
    ==> (nsum:(num->bool)->(num->num)->num) (0..(n:num))
        (\(i:num). if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
        (if (b:num->bool) ((SUC:num->num) (n:num))
         then 2 * 2 EXP (n:num)
         else 0) <
        (2 * 2 EXP (n:num)) * 2 [10] from ARITH_TAC;
    (nsum:(num->bool)->(num->num)->num) (0..(n:num))
    (\(i:num). if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) <
    2 EXP ((n:num) + 1)
    ==> (if 0 <= (SUC:num->num) (n:num)
         then (nsum:(num->bool)->(num->num)->num) (0..(n:num))
              (\(i:num).
                   if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
              (if (b:num->bool) ((SUC:num->num) (n:num))
               then 2 EXP (SUC:num->num) (n:num)
               else 0)
         else (nsum:(num->bool)->(num->num)->num) (0..(n:num))
              (\(i:num).
                   if (b:num->bool) (i:num) then 2 EXP (i:num) else 0)) <
        2 EXP ((SUC:num->num) (n:num) + 1) [11]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_0; EXP_ADD; EXP_1; EXP]),10;
    (if 0 <= (SUC:num->num) (n:num)
     then (nsum:(num->bool)->(num->num)->num) (0..(n:num))
          (\(i:num).
               if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
          (if (b:num->bool) ((SUC:num->num) (n:num))
           then 2 EXP (SUC:num->num) (n:num)
           else 0)
     else (nsum:(num->bool)->(num->num)->num) (0..(n:num))
          (\(i:num).
               if (b:num->bool) (i:num) then 2 EXP (i:num) else 0)) <
    2 EXP ((SUC:num->num) (n:num) + 1) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),9,11;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),9,12;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),7,8;
|miz}));;

let BINARY_DIV_POW2 = Miz3_inline.prove
 (`!n. (nsum(0..n) (\i. if b(i) then 2 EXP i else 0)) DIV (2 EXP (SUC n)) = 0`,
  ("@binding:100/realsuncountable.ml:30:4:BINARY_DIV_POW2:0", {miz|parameter b be num->bool;
!(n:num). (nsum (0..n) (\i. if b i then 2 EXP i else 0) DIV 2 EXP SUC n = 0) by SIMP_TAC [ADD1; DIV_LT; BINARY_BOUND];
|miz}));;

let PLUS_MOD_REFL = Miz3_inline.prove
 (`!a b. ~(b = 0) ==> (a + b) MOD b = a MOD b`,
  ("@binding:100/realsuncountable.ml:34:4:PLUS_MOD_REFL:0", {miz|forall a b. ~(b = 0) ==> (a + b) MOD b = a MOD b
proof
  let a b be num;
  assume ~(b = 0) [hyp];
  exists q. a + b = a + q * b [sufficient] by MESON_TAC [MULT_CLAUSES], hyp;
qed by MATCH_MP_TAC MOD_EQ, sufficient;
|miz}));;

let BINARY_PLUS_DIV_POW2 = Miz3_inline.prove
 (`!n. (nsum(0..n) (\i. if b(i) then 2 EXP i else 0) + 2 EXP (SUC n))
       DIV (2 EXP (SUC n)) = 1`,
  ("@binding:100/realsuncountable.ml:38:4:BINARY_PLUS_DIV_POW2:0", {miz|parameter b be num->bool;
!(n:num). ((nsum (0..n) (\i. if b i then 2 EXP i else 0) + 2 EXP SUC n) DIV
2 EXP SUC n =
1)
proof
  let n be num;
  exists r.
      nsum (0..n) (\i. if b i then 2 EXP i else 0) + 2 EXP SUC n =
      1 * 2 EXP SUC n + r /\
      r < 2 EXP SUC n [sufficient]
  proof
    take nsum (0..n) (\i. if b i then 2 EXP i else 0);
  qed by (ASM_REWRITE_TAC [BINARY_BOUND; ADD1] THEN REWRITE_TAC [ADD_AC; MULT_CLAUSES]);
qed by MATCH_MP_TAC DIV_UNIQ, sufficient;
|miz}));;

let BINARY_UNIQUE_LEMMA = Miz3_inline.prove
 (`!n. nsum(0..n) (\i. if b(i) then 2 EXP i else 0) =
       nsum(0..n) (\i. if c(i) then 2 EXP i else 0)
       ==> !i. i <= n ==> (b(i) <=> c(i))`,
  ("@binding:100/realsuncountable.ml:46:4:BINARY_UNIQUE_LEMMA:0", {miz|parameter b c be num->bool;
!(n:num).
    (nsum:(num->bool)->(num->num)->num) (0..(n:num))
    (\(i:num). if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) =
    (nsum:(num->bool)->(num->num)->num) (0..(n:num))
    (\(i:num). if (c:num->bool) (i:num) then 2 EXP (i:num) else 0)
    ==> (!(i:num).
             (i:num) <= (n:num)
             ==> (b:num->bool) (i:num) = (c:num->bool) (i:num)) [1]
proof
  (if (b:num->bool) 0 then 2 EXP 0 else 0) =
  (if (c:num->bool) 0 then 2 EXP 0 else 0)
  ==> (!(i:num). (i:num) = 0 ==> (b:num->bool) 0 = (c:num->bool) 0) [2]
    by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [ARITH]));
  (if (b:num->bool) 0 then 2 EXP 0 else 0) =
  (if (c:num->bool) 0 then 2 EXP 0 else 0)
  ==> (!(i:num).
           (i:num) <= 0
           ==> (b:num->bool) (i:num) = (c:num->bool) (i:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LE]),2;
  (nsum:(num->bool)->(num->num)->num) (0..0)
  (\(i:num). if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) =
  (nsum:(num->bool)->(num->num)->num) (0..0)
  (\(i:num). if (c:num->bool) (i:num) then 2 EXP (i:num) else 0)
  ==> (!(i:num).
           (i:num) <= 0
           ==> (b:num->bool) (i:num) = (c:num->bool) (i:num)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),3;
  !(n:num).
      ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
       (\(i:num). if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) =
       (nsum:(num->bool)->(num->num)->num) (0..(n:num))
       (\(i:num). if (c:num->bool) (i:num) then 2 EXP (i:num) else 0)
       ==> (!(i:num).
                (i:num) <= (n:num)
                ==> (b:num->bool) (i:num) = (c:num->bool) (i:num)))
      ==> (nsum:(num->bool)->(num->num)->num)
          (0..(SUC:num->num) (n:num))
          (\(i:num).
               if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) =
          (nsum:(num->bool)->(num->num)->num)
          (0..(SUC:num->num) (n:num))
          (\(i:num).
               if (c:num->bool) (i:num) then 2 EXP (i:num) else 0)
      ==> (!(i:num).
               (i:num) <= (SUC:num->num) (n:num)
               ==> (b:num->bool) (i:num) = (c:num->bool) (i:num)) [5]
  proof
    let n be num;
    assume (nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) =
           (nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (c:num->bool) (i:num) then 2 EXP (i:num) else 0)
           ==> (!(i:num).
                    (i:num) <= (n:num)
                    ==> (b:num->bool) (i:num) = (c:num->bool) (i:num)) [6];
    !(i:num).
        (i:num) = (SUC:num->num) (n:num)
        ==> (nsum:(num->bool)->(num->num)->num) (0..(n:num))
            (\(i:num).
                 if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
            (if (b:num->bool) ((SUC:num->num) (n:num))
             then 2 EXP (SUC:num->num) (n:num)
             else 0) =
            (nsum:(num->bool)->(num->num)->num) (0..(n:num))
            (\(i:num).
                 if (c:num->bool) (i:num) then 2 EXP (i:num) else 0) +
            (if (c:num->bool) ((SUC:num->num) (n:num))
             then 2 EXP (SUC:num->num) (n:num)
             else 0)
        ==> (b:num->bool) (i:num) = (c:num->bool) (i:num) [7]
    proof
      let i be num;
      assume (i:num) = (SUC:num->num) (n:num) [8];
      assume (nsum:(num->bool)->(num->num)->num) (0..(n:num))
             (\(i:num).
                if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
             (if (b:num->bool) ((SUC:num->num) (n:num))
              then 2 EXP (SUC:num->num) (n:num)
              else 0) =
             (nsum:(num->bool)->(num->num)->num) (0..(n:num))
             (\(i:num).
                if (c:num->bool) (i:num) then 2 EXP (i:num) else 0) +
             (if (c:num->bool) ((SUC:num->num) (n:num))
              then 2 EXP (SUC:num->num) (n:num)
              else 0) [9];
      (c:num->bool) ((SUC:num->num) (n:num))
      ==> (b:num->bool) ((SUC:num->num) (n:num))
      ==> (\(x:num). (x:num) DIV 2 EXP (SUC:num->num) (n:num))
          ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
           2 EXP (SUC:num->num) (n:num)) =
          (\(x:num). (x:num) DIV 2 EXP (SUC:num->num) (n:num))
          ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (c:num->bool) (i:num) then 2 EXP (i:num) else 0) +
           2 EXP (SUC:num->num) (n:num))
      ==> (T:bool) = (T:bool) [10]
      proof
        assume (c:num->bool) ((SUC:num->num) (n:num)) [11];
        assume (b:num->bool) ((SUC:num->num) (n:num)) [12];
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ADD_CLAUSES; BINARY_DIV_POW2; BINARY_PLUS_DIV_POW2])),6,12,11;
      ~(c:num->bool) ((SUC:num->num) (n:num))
      ==> (b:num->bool) ((SUC:num->num) (n:num))
      ==> (\(x:num). (x:num) DIV 2 EXP (SUC:num->num) (n:num))
          ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
           2 EXP (SUC:num->num) (n:num)) =
          (\(x:num). (x:num) DIV 2 EXP (SUC:num->num) (n:num))
          ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (c:num->bool) (i:num) then 2 EXP (i:num) else 0) +
           0)
      ==> (T:bool) = (F:bool) [13]
      proof
        assume ~(c:num->bool) ((SUC:num->num) (n:num)) [14];
        assume (b:num->bool) ((SUC:num->num) (n:num)) [15];
        ~(1 = 0) [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ARITH_EQ]),6,15,14;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [ADD_CLAUSES; BINARY_DIV_POW2; BINARY_PLUS_DIV_POW2])),6,15,14,16;
      (c:num->bool) ((SUC:num->num) (n:num))
      ==> ~(b:num->bool) ((SUC:num->num) (n:num))
      ==> (\(x:num). (x:num) DIV 2 EXP (SUC:num->num) (n:num))
          ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
           0) =
          (\(x:num). (x:num) DIV 2 EXP (SUC:num->num) (n:num))
          ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (c:num->bool) (i:num) then 2 EXP (i:num) else 0) +
           2 EXP (SUC:num->num) (n:num))
      ==> (F:bool) = (T:bool) [17]
      proof
        assume (c:num->bool) ((SUC:num->num) (n:num)) [18];
        assume ~(b:num->bool) ((SUC:num->num) (n:num)) [19];
        ~(0 = 1) [20]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ARITH_EQ]),6,19,18;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [ADD_CLAUSES; BINARY_DIV_POW2; BINARY_PLUS_DIV_POW2])),6,19,18,20;
      ~(c:num->bool) ((SUC:num->num) (n:num))
      ==> ~(b:num->bool) ((SUC:num->num) (n:num))
      ==> (\(x:num). (x:num) DIV 2 EXP (SUC:num->num) (n:num))
          ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
           0) =
          (\(x:num). (x:num) DIV 2 EXP (SUC:num->num) (n:num))
          ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (c:num->bool) (i:num) then 2 EXP (i:num) else 0) +
           0)
      ==> (F:bool) = (F:bool) [21]
      proof
        assume ~(c:num->bool) ((SUC:num->num) (n:num)) [22];
        assume ~(b:num->bool) ((SUC:num->num) (n:num)) [23];
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ADD_CLAUSES; BINARY_DIV_POW2; BINARY_PLUS_DIV_POW2])),6,23,22;
      (\(x:num). (x:num) DIV 2 EXP (SUC:num->num) (n:num))
      ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
       (\(i:num). if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
       (if (b:num->bool) ((SUC:num->num) (n:num))
        then 2 EXP (SUC:num->num) (n:num)
        else 0)) =
      (\(x:num). (x:num) DIV 2 EXP (SUC:num->num) (n:num))
      ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
       (\(i:num). if (c:num->bool) (i:num) then 2 EXP (i:num) else 0) +
       (if (c:num->bool) ((SUC:num->num) (n:num))
        then 2 EXP (SUC:num->num) (n:num)
        else 0))
      ==> (b:num->bool) ((SUC:num->num) (n:num)) =
          (c:num->bool) ((SUC:num->num) (n:num)) [24]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 4 (REPEAT COND_CASES_TAC)),6,10,13,17,21;
      (b:num->bool) ((SUC:num->num) (n:num)) =
      (c:num->bool) ((SUC:num->num) (n:num)) [25]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (AP_TERM (parse_term "\\x. x DIV (2 EXP (SUC n))")))),6,9,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_THEN (parse_term "i = SUC n") SUBST_ALL_TAC),6,9,8,25;
    !(i:num).
        (i:num) <= (n:num)
        ==> (nsum:(num->bool)->(num->num)->num) (0..(n:num))
            (\(i:num).
                 if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
            (if (b:num->bool) ((SUC:num->num) (n:num))
             then 2 EXP (SUC:num->num) (n:num)
             else 0) =
            (nsum:(num->bool)->(num->num)->num) (0..(n:num))
            (\(i:num).
                 if (c:num->bool) (i:num) then 2 EXP (i:num) else 0) +
            (if (c:num->bool) ((SUC:num->num) (n:num))
             then 2 EXP (SUC:num->num) (n:num)
             else 0)
        ==> (b:num->bool) (i:num) = (c:num->bool) (i:num) [26]
    proof
      let i be num;
      assume (i:num) <= (n:num) [27];
      assume (nsum:(num->bool)->(num->num)->num) (0..(n:num))
             (\(i:num).
                  if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
             (if (b:num->bool) ((SUC:num->num) (n:num))
              then 2 EXP (SUC:num->num) (n:num)
              else 0) =
             (nsum:(num->bool)->(num->num)->num) (0..(n:num))
             (\(i:num).
                  if (c:num->bool) (i:num) then 2 EXP (i:num) else 0) +
             (if (c:num->bool) ((SUC:num->num) (n:num))
              then 2 EXP (SUC:num->num) (n:num)
              else 0) [28];
      (c:num->bool) ((SUC:num->num) (n:num))
      ==> (b:num->bool) ((SUC:num->num) (n:num))
      ==> (\(x:num). (x:num) MOD 2 EXP (SUC:num->num) (n:num))
          ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
           2 EXP (SUC:num->num) (n:num)) =
          (\(x:num). (x:num) MOD 2 EXP (SUC:num->num) (n:num))
          ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (c:num->bool) (i:num) then 2 EXP (i:num) else 0) +
           2 EXP (SUC:num->num) (n:num))
      ==> (b:num->bool) (i:num) = (c:num->bool) (i:num) [29]
      proof
        assume (c:num->bool) ((SUC:num->num) (n:num)) [30];
        assume (b:num->bool) ((SUC:num->num) (n:num)) [31];
        (nsum:(num->bool)->(num->num)->num) (0..(n:num))
        (\(i:num). if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) =
        (nsum:(num->bool)->(num->num)->num) (0..(n:num))
        (\(i:num). if (c:num->bool) (i:num) then 2 EXP (i:num) else 0)
        ==> (b:num->bool) (i:num) = (c:num->bool) (i:num) [32]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_REFL]),6,27,31,30;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC
  [ADD_CLAUSES; BINARY_BOUND; MOD_LT; PLUS_MOD_REFL; EXP_EQ_0; ARITH; ADD1])),6,27,31,30,32;
      ~(c:num->bool) ((SUC:num->num) (n:num))
      ==> (b:num->bool) ((SUC:num->num) (n:num))
      ==> (\(x:num). (x:num) MOD 2 EXP (SUC:num->num) (n:num))
          ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
           2 EXP (SUC:num->num) (n:num)) =
          (\(x:num). (x:num) MOD 2 EXP (SUC:num->num) (n:num))
          ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (c:num->bool) (i:num) then 2 EXP (i:num) else 0) +
           0)
      ==> (b:num->bool) (i:num) = (c:num->bool) (i:num) [33]
      proof
        assume ~(c:num->bool) ((SUC:num->num) (n:num)) [34];
        assume (b:num->bool) ((SUC:num->num) (n:num)) [35];
        (nsum:(num->bool)->(num->num)->num) (0..(n:num))
        (\(i:num). if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) =
        (nsum:(num->bool)->(num->num)->num) (0..(n:num))
        (\(i:num). if (c:num->bool) (i:num) then 2 EXP (i:num) else 0)
        ==> (b:num->bool) (i:num) = (c:num->bool) (i:num) [36]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_REFL]),6,27,35,34;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC
  [ADD_CLAUSES; BINARY_BOUND; MOD_LT; PLUS_MOD_REFL; EXP_EQ_0; ARITH; ADD1])),6,27,35,34,36;
      (c:num->bool) ((SUC:num->num) (n:num))
      ==> ~(b:num->bool) ((SUC:num->num) (n:num))
      ==> (\(x:num). (x:num) MOD 2 EXP (SUC:num->num) (n:num))
          ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
           0) =
          (\(x:num). (x:num) MOD 2 EXP (SUC:num->num) (n:num))
          ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (c:num->bool) (i:num) then 2 EXP (i:num) else 0) +
           2 EXP (SUC:num->num) (n:num))
      ==> (b:num->bool) (i:num) = (c:num->bool) (i:num) [37]
      proof
        assume (c:num->bool) ((SUC:num->num) (n:num)) [38];
        assume ~(b:num->bool) ((SUC:num->num) (n:num)) [39];
        (nsum:(num->bool)->(num->num)->num) (0..(n:num))
        (\(i:num). if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) =
        (nsum:(num->bool)->(num->num)->num) (0..(n:num))
        (\(i:num). if (c:num->bool) (i:num) then 2 EXP (i:num) else 0)
        ==> (b:num->bool) (i:num) = (c:num->bool) (i:num) [40]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_REFL]),6,27,39,38;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC
  [ADD_CLAUSES; BINARY_BOUND; MOD_LT; PLUS_MOD_REFL; EXP_EQ_0; ARITH; ADD1])),6,27,39,38,40;
      ~(c:num->bool) ((SUC:num->num) (n:num))
      ==> ~(b:num->bool) ((SUC:num->num) (n:num))
      ==> (\(x:num). (x:num) MOD 2 EXP (SUC:num->num) (n:num))
          ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
           0) =
          (\(x:num). (x:num) MOD 2 EXP (SUC:num->num) (n:num))
          ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(i:num).
                if (c:num->bool) (i:num) then 2 EXP (i:num) else 0) +
           0)
      ==> (b:num->bool) (i:num) = (c:num->bool) (i:num) [41]
      proof
        assume ~(c:num->bool) ((SUC:num->num) (n:num)) [42];
        assume ~(b:num->bool) ((SUC:num->num) (n:num)) [43];
        (nsum:(num->bool)->(num->num)->num) (0..(n:num))
        (\(i:num). if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) =
        (nsum:(num->bool)->(num->num)->num) (0..(n:num))
        (\(i:num). if (c:num->bool) (i:num) then 2 EXP (i:num) else 0)
        ==> (b:num->bool) (i:num) = (c:num->bool) (i:num) [44]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_REFL]),6,27,43,42;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC
  [ADD_CLAUSES; BINARY_BOUND; MOD_LT; PLUS_MOD_REFL; EXP_EQ_0; ARITH; ADD1])),6,27,43,42,44;
      (\(x:num). (x:num) MOD 2 EXP (SUC:num->num) (n:num))
      ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
       (\(i:num). if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
       (if (b:num->bool) ((SUC:num->num) (n:num))
        then 2 EXP (SUC:num->num) (n:num)
        else 0)) =
      (\(x:num). (x:num) MOD 2 EXP (SUC:num->num) (n:num))
      ((nsum:(num->bool)->(num->num)->num) (0..(n:num))
       (\(i:num). if (c:num->bool) (i:num) then 2 EXP (i:num) else 0) +
       (if (c:num->bool) ((SUC:num->num) (n:num))
        then 2 EXP (SUC:num->num) (n:num)
        else 0))
      ==> (b:num->bool) (i:num) = (c:num->bool) (i:num) [45]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 4 (REPEAT COND_CASES_TAC)),6,27,29,33,37,41;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (AP_TERM (parse_term "\\x. x MOD (2 EXP (SUC n))")))),6,28,27,45;
    (nsum:(num->bool)->(num->num)->num) (0..(n:num))
    (\(i:num). if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
    (if (b:num->bool) ((SUC:num->num) (n:num))
     then 2 EXP (SUC:num->num) (n:num)
     else 0) =
    (nsum:(num->bool)->(num->num)->num) (0..(n:num))
    (\(i:num). if (c:num->bool) (i:num) then 2 EXP (i:num) else 0) +
    (if (c:num->bool) ((SUC:num->num) (n:num))
     then 2 EXP (SUC:num->num) (n:num)
     else 0)
    ==> (!(i:num).
             (i:num) = (SUC:num->num) (n:num) \/ (i:num) <= (n:num)
             ==> (b:num->bool) (i:num) = (c:num->bool) (i:num)) [46]
      by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),6,7,26;
    (nsum:(num->bool)->(num->num)->num) (0..(n:num))
    (\(i:num). if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
    (if (b:num->bool) ((SUC:num->num) (n:num))
     then 2 EXP (SUC:num->num) (n:num)
     else 0) =
    (nsum:(num->bool)->(num->num)->num) (0..(n:num))
    (\(i:num). if (c:num->bool) (i:num) then 2 EXP (i:num) else 0) +
    (if (c:num->bool) ((SUC:num->num) (n:num))
     then 2 EXP (SUC:num->num) (n:num)
     else 0)
    ==> (!(i:num).
             (i:num) <= (SUC:num->num) (n:num)
             ==> (b:num->bool) (i:num) = (c:num->bool) (i:num)) [47]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE]),6,46;
    (if 0 <= (SUC:num->num) (n:num)
     then (nsum:(num->bool)->(num->num)->num) (0..(n:num))
          (\(i:num).
               if (b:num->bool) (i:num) then 2 EXP (i:num) else 0) +
          (if (b:num->bool) ((SUC:num->num) (n:num))
           then 2 EXP (SUC:num->num) (n:num)
           else 0)
     else (nsum:(num->bool)->(num->num)->num) (0..(n:num))
          (\(i:num).
               if (b:num->bool) (i:num) then 2 EXP (i:num) else 0)) =
    (if 0 <= (SUC:num->num) (n:num)
     then (nsum:(num->bool)->(num->num)->num) (0..(n:num))
          (\(i:num).
               if (c:num->bool) (i:num) then 2 EXP (i:num) else 0) +
          (if (c:num->bool) ((SUC:num->num) (n:num))
           then 2 EXP (SUC:num->num) (n:num)
           else 0)
     else (nsum:(num->bool)->(num->num)->num) (0..(n:num))
          (\(i:num).
               if (c:num->bool) (i:num) then 2 EXP (i:num) else 0))
    ==> (!(i:num).
             (i:num) <= (SUC:num->num) (n:num)
             ==> (b:num->bool) (i:num) = (c:num->bool) (i:num)) [48]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE_0]),6,47;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NSUM_CLAUSES_NUMSEG]),6,48;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
|miz}));;

let COUNTABLE_REPEATING = Miz3_inline.prove
 (`countable repeating`,
  ("@binding:100/realsuncountable.ml:65:4:COUNTABLE_REPEATING:0", {miz|countable repeating
proof
  repeating <=_c (:num) [sufficient]
  proof
    repeating <=_c (:num) *_c (:num) /\ (:num) *_c (:num) <=_c (:num) [sufficient2]
    proof
      thus repeating <=_c (:num) *_c (:num)
      proof
        exists f.
            (forall x. x IN repeating ==> f x IN (:num) *_c (:num)) /\
            (forall x y.
                 x IN repeating /\ y IN repeating /\ f x = f y ==> x = y) [sufficient4]
        proof
          take \s.
              let n = (minimal n. forall m. m >= n ==> s m) in
              n,nsum (0..n) (\i. if s i then 2 EXP i else 0);
          (forall x.
               (exists n. forall m. m >= n ==> x m)
               ==> (let n = (minimal n. forall m. m >= n ==> x m) in
                    n,nsum (0..n) (\i. if x i then 2 EXP i else 0)) IN
                   (:num) *_c (:num)) /\
          (forall x y.
               (exists n. forall m. m >= n ==> x m) /\
               (exists n. forall m. m >= n ==> y m) /\
               (let n = (minimal n. forall m. m >= n ==> x m) in
                n,nsum (0..n) (\i. if x i then 2 EXP i else 0)) =
               (let n = (minimal n. forall m. m >= n ==> y m) in
                n,nsum (0..n) (\i. if y i then 2 EXP i else 0))
               ==> x = y) [sufficient5]
          proof
            thus forall x.
                (exists n. forall m. m >= n ==> x m)
                ==> (let n = (minimal n. forall m. m >= n ==> x m) in
                     n,nsum (0..n) (\i. if x i then 2 EXP i else 0)) IN
                    (:num) *_c (:num)
            proof
              let x be num->bool;
              now [sufficient16]
                let n be num;
                assume (minimal n. forall m. m >= n ==> x m) = n [hyp4];
                thus (exists n. forall m. m >= n ==> x m)
                ==> n,nsum (0..n) (\i. if x i then 2 EXP i else 0) IN (:num) *_c (:num) by (REWRITE_TAC [mul_c; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC []), hyp4;
              end;
            qed by LET_TAC, sufficient16;
            thus forall x y.
                (exists n. forall m. m >= n ==> x m) /\
                (exists n. forall m. m >= n ==> y m) /\
                (let n = (minimal n. forall m. m >= n ==> x m) in
                 n,nsum (0..n) (\i. if x i then 2 EXP i else 0)) =
                (let n = (minimal n. forall m. m >= n ==> y m) in
                 n,nsum (0..n) (\i. if y i then 2 EXP i else 0))
                ==> x = y
            proof
              now [sufficient6]
                let s t be num->bool;
                thus (exists n. forall m. m >= n ==> s m) /\
                (exists n. forall m. m >= n ==> t m) /\
                (let n = (minimal n. forall m. m >= n ==> s m) in
                 n,nsum (0..n) (\i. if s i then 2 EXP i else 0)) =
                (let n = (minimal n. forall m. m >= n ==> t m) in
                 n,nsum (0..n) (\i. if t i then 2 EXP i else 0))
                ==> s = t
                proof
                  ((forall m. m >= (minimal n. forall m. m >= n ==> s m) ==> s m) /\
                   (forall m.
                        m < (minimal n. forall m. m >= n ==> s m)
                        ==> ~(forall m'. m' >= m ==> s m'))) /\
                  ((forall m. m >= (minimal n. forall m. m >= n ==> t m) ==> t m) /\
                   (forall m.
                        m < (minimal n. forall m. m >= n ==> t m)
                        ==> ~(forall m'. m' >= m ==> t m'))) /\
                  (let n = (minimal n. forall m. m >= n ==> s m) in
                   n,nsum (0..n) (\i. if s i then 2 EXP i else 0)) =
                  (let n = (minimal n. forall m. m >= n ==> t m) in
                   n,nsum (0..n) (\i. if t i then 2 EXP i else 0))
                  ==> s = t [sufficient7]
                  proof
                    now [sufficient8]
                      let k be num;
                      assume (minimal n. forall m. m >= n ==> s m) = k [hyp];
                      thus ((forall m. m >= k ==> s m) /\
                       (forall m. m < k ==> ~(forall m'. m' >= m ==> s m'))) /\
                      ((forall m. m >= (minimal n. forall m. m >= n ==> t m) ==> t m) /\
                       (forall m.
                            m < (minimal n. forall m. m >= n ==> t m)
                            ==> ~(forall m'. m' >= m ==> t m'))) /\
                      (let n = k in n,nsum (0..n) (\i. if s i then 2 EXP i else 0)) =
                      (let n = (minimal n. forall m. m >= n ==> t m) in
                       n,nsum (0..n) (\i. if t i then 2 EXP i else 0))
                      ==> s = t
                      proof
                        now [sufficient9]
                          let l be num;
                          assume (minimal n. forall m. m >= n ==> t m) = l [hyp2];
                          thus ((forall m. m >= k ==> s m) /\
                           (forall m. m < k ==> ~(forall m'. m' >= m ==> s m'))) /\
                          ((forall m. m >= l ==> t m) /\
                           (forall m. m < l ==> ~(forall m'. m' >= m ==> t m'))) /\
                          (let n = k in n,nsum (0..n) (\i. if s i then 2 EXP i else 0)) =
                          (let n = l in n,nsum (0..n) (\i. if t i then 2 EXP i else 0))
                          ==> s = t
                          proof
                            ((forall m. m >= k ==> s m) /\
                             (forall m. m < k ==> ~(forall m'. m' >= m ==> s m'))) /\
                            ((forall m. m >= l ==> t m) /\
                             (forall m. m < l ==> ~(forall m'. m' >= m ==> t m'))) /\
                            k = l /\
                            nsum (0..k) (\i. if s i then 2 EXP i else 0) =
                            nsum (0..l) (\i. if t i then 2 EXP i else 0)
                            ==> s = t [sufficient10]
                            proof
                              ((forall m. m >= k ==> s m) /\
                               (forall m. m < k ==> ~(forall m'. m' >= m ==> s m'))) /\
                              ((forall m. m >= l ==> t m) /\
                               (forall m. m < l ==> ~(forall m'. m' >= m ==> t m'))) /\
                              k = l /\
                              nsum (0..k) (\i. if s i then 2 EXP i else 0) =
                              nsum (0..l) (\i. if t i then 2 EXP i else 0)
                              ==> s = t [sufficient11]
                              proof
                                cases;
                                suppose l = k [case_hyp];
                                  ((forall m. m >= k ==> s m) /\
                                   (forall m. m < k ==> ~(forall m'. m' >= m ==> s m'))) /\
                                  ((forall m. m >= k ==> t m) /\
                                   (forall m. m < k ==> ~(forall m'. m' >= m ==> t m'))) /\
                                  nsum (0..k) (\i. if s i then 2 EXP i else 0) =
                                  nsum (0..k) (\i. if t i then 2 EXP i else 0)
                                  ==> s = t [sufficient12]
                                  proof
                                    ((forall m. m >= k ==> s m) /\
                                     (forall m. m < k ==> ~(forall m'. m' >= m ==> s m'))) /\
                                    ((forall m. m >= k ==> t m) /\
                                     (forall m. m < k ==> ~(forall m'. m' >= m ==> t m'))) /\
                                    nsum (0..k) (\i. if s i then 2 EXP i else 0) =
                                    nsum (0..k) (\i. if t i then 2 EXP i else 0)
                                    ==> s = t [sufficient13]
                                    proof
                                      ((forall m. k <= m ==> s m) /\
                                       (forall m. m < k ==> ~(forall m'. m <= m' ==> s m'))) /\
                                      ((forall m. k <= m ==> t m) /\
                                       (forall m. m < k ==> ~(forall m'. m <= m' ==> t m'))) /\
                                      nsum (0..k) (\i. if s i then 2 EXP i else 0) =
                                      nsum (0..k) (\i. if t i then 2 EXP i else 0)
                                      ==> (forall x. s x <=> t x) [sufficient14]
                                      proof
                                        assume ((forall m. k <= m ==> s m) /\
                                         (forall m. m < k ==> ~(forall m'. m <= m' ==> s m'))) /\
                                        ((forall m. k <= m ==> t m) /\
                                         (forall m. m < k ==> ~(forall m'. m <= m' ==> t m'))) /\
                                        nsum (0..k) (\i. if s i then 2 EXP i else 0) =
                                        nsum (0..k) (\i. if t i then 2 EXP i else 0) [hyp3];
                                        forall m. k <= m ==> s m [part] by MESON_TAC, hyp3;
                                        forall m. m < k ==> ~(forall m'. m <= m' ==> s m') [part2] by MESON_TAC, hyp3;
                                        forall m. k <= m ==> t m [part3] by MESON_TAC, hyp3;
                                        forall m. m < k ==> ~(forall m'. m <= m' ==> t m') [part4] by MESON_TAC, hyp3;
                                        nsum (0..k) (\i. if s i then 2 EXP i else 0) =
                                        nsum (0..k) (\i. if t i then 2 EXP i else 0) [part5] by MESON_TAC, hyp3;
                                        (forall i. i <= k ==> (s i <=> t i)) ==> (forall x. s x <=> t x) [sufficient15] by ASM_MESON_TAC [LE_CASES], part, part2, part3, part4;
                                      qed by FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP BINARY_UNIQUE_LEMMA)), part, part2, part3, part4, part5, sufficient15;
                                    qed by REWRITE_TAC [FUN_EQ_THM; GE], sufficient14;
                                  qed by FIRST_X_ASSUM SUBST_ALL_TAC, case_hyp, sufficient13;
                                qed by ASM_REWRITE_TAC [], case_hyp, sufficient12;
                                suppose ~(l = k) [case_hyp2];
                                qed by ASM_REWRITE_TAC [], case_hyp2;
                              end;
                            qed by REPEAT (POP_ASSUM (K ALL_TAC)), hyp, hyp2, sufficient11;
                          qed by ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ], hyp, hyp2, sufficient10;
                        end;
                      qed by ABBREV_TAC (parse_term "l = minimal n. !m. m >= n ==> t m"), hyp, sufficient9;
                    end;
                  qed by ABBREV_TAC (parse_term "k = minimal n. !m. m >= n ==> s m"), sufficient8;
                qed by ONCE_REWRITE_TAC [MINIMAL], sufficient7;
              end;
            qed by MAP_EVERY X_GEN_TAC [parse_term "s:num->bool"; parse_term "t:num->bool"], sufficient6;
          end;
        qed by REWRITE_TAC [repeating; IN_ELIM_THM], sufficient5;
      qed by REWRITE_TAC [le_c], sufficient4;
      thus (:num) *_c (:num) <=_c (:num)
      proof
        (:num) *_c (:num) =_c (:num) [sufficient3] by REWRITE_TAC [CARD_SQUARE_NUM];
      qed by MATCH_MP_TAC CARD_EQ_IMP_LE, sufficient3;
    end;
  qed by TRANS_TAC CARD_LE_TRANS (parse_term "(UNIV:num->bool) *_c (UNIV:num->bool)"), sufficient2;
qed by REWRITE_TAC [countable], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Canonical digits and their uncountability.                                *)
(* ------------------------------------------------------------------------- *)

let canonical = new_definition
 `canonical = {s:num->bool | !n. ?m. m >= n /\ ~(s m)}`;;

let UNCOUNTABLE_CANONICAL = Miz3_inline.prove
 (`~countable canonical`,
  ("@binding:100/realsuncountable.ml:97:4:UNCOUNTABLE_CANONICAL:0", {miz|~countable canonical
proof
  ~(canonical <=_c (:num)) [sufficient]
  proof
    now [sufficient2]
      assume canonical <=_c (:num) [hyp];
      thus false
      proof
        (:num) <_c (:num->bool) ==> false [sufficient3]
        proof
          (:num->bool) <=_c (:num) [sufficient4]
          proof
            (canonical INTER repeating = {}
             ==> canonical UNION repeating =_c canonical +_c repeating)
            ==> (:num->bool) <=_c (:num) [sufficient5]
            proof
              canonical INTER repeating = {} [first] by (REWRITE_TAC
                [EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM; canonical; repeating; GE] THEN MESON_TAC []), hyp;
              canonical UNION repeating =_c canonical +_c repeating
              ==> (:num->bool) <=_c (:num) [second]
              proof
                canonical UNION repeating = (:num->bool) [first2] by (REWRITE_TAC
                  [EXTENSION; IN_UNION; IN_ELIM_THM; canonical; repeating; GE; IN_UNIV] THEN MESON_TAC []), hyp;
                (:num->bool) =_c canonical +_c repeating ==> (:num->bool) <=_c (:num) [second2]
                proof
                  assume (:num->bool) =_c canonical +_c repeating [hyp2];
                  (:num->bool) <=_c canonical +_c repeating /\
                  canonical +_c repeating <=_c (:num) [sufficient6]
                  proof
                    canonical +_c repeating <=_c (:num) [sufficient7]
                    proof
                      canonical +_c repeating <=_c (:num) +_c (:num) /\
                      (:num) +_c (:num) <=_c (:num) [sufficient8]
                      proof
                        thus canonical +_c repeating <=_c (:num) +_c (:num) by ASM_MESON_TAC [countable; COUNTABLE_REPEATING; CARD_LE_ADD], hyp, hyp2;
                        thus (:num) +_c (:num) <=_c (:num)
                        proof
                          INFINITE (:num) /\ (:num) <=_c (:num) [sufficient9] by REWRITE_TAC [num_INFINITE; CARD_LE_REFL];
                        qed by MATCH_MP_TAC CARD_ADD_ABSORB_LE, sufficient9;
                      end;
                    qed by TRANS_TAC CARD_LE_TRANS (parse_term "(UNIV:num->bool) +_c (UNIV:num->bool)"), hyp, hyp2, sufficient8;
                  qed by ASM_SIMP_TAC [CARD_EQ_IMP_LE], hyp, hyp2, sufficient7;
                qed by TRANS_TAC CARD_LE_TRANS (parse_term "canonical +_c repeating"), hyp, hyp2, sufficient6;
              qed by SUBGOAL_THEN (parse_term "canonical UNION repeating = UNIV") SUBST1_TAC, hyp, first2, second2;
            qed by ANTS_TAC, hyp, first, second;
          qed by MP_TAC
            (ISPECL [parse_term "canonical"; parse_term "repeating"]
               CARD_DISJOINT_UNION), hyp, sufficient5;
        qed by REWRITE_TAC [CARD_NOT_LT], sufficient4;
      qed by MP_TAC (INST_TYPE [((parse_type "num"), (parse_type "A"))] CANTOR_THM_UNIV), hyp, sufficient3;
    end;
  qed by STRIP_TAC, sufficient2;
qed by REWRITE_TAC [countable], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Injection of canonical digits into the reals.                             *)
(* ------------------------------------------------------------------------- *)

needs "Library/analysis.ml";;

prioritize_real();;

let SUM_BINSEQUENCE_LBOUND = Miz3_inline.prove
 (`!m n. &0 <= sum(m,n) (\i. if s(i) then inv(&2 pow i) else &0)`,
  ("@binding:100/realsuncountable.ml:129:4:SUM_BINSEQUENCE_LBOUND:0", {miz|parameter s be num->bool;
forall m n. &0 <= sum (m,n) (\i. if s i then inv (&2 pow i) else &0)
proof
  forall n. &0 <= (\i. if s i then inv (&2 pow i) else &0) n [sufficient]
  proof
    let n be num;
    &0 <= (if s n then inv (&2 pow n) else &0) [sufficient2]
    proof
      now [first]
        assume s n [hyp];
        thus &0 <= inv (&2 pow n) by (REWRITE_TAC [REAL_LE_REFL; REAL_LE_INV_EQ] THEN SIMP_TAC [REAL_POW_LE; REAL_POS]), hyp;
      end;
      &0 <= &0 [second] by REWRITE_TAC [REAL_LE_REFL; REAL_LE_INV_EQ];
    qed by COND_CASES_TAC, first, second;
  qed by REWRITE_TAC [], sufficient2;
qed by MATCH_MP_TAC SUM_POS, sufficient;
|miz}));;

let SUM_BINSEQUENCE_UBOUND_SHARP = Miz3_inline.prove
 (`!s m n. sum(m,n) (\i. if s(i) then inv(&2 pow i) else &0)
             <= &2 / &2 pow m - &2 / &2 pow (m + n)`,
  ("@binding:100/realsuncountable.ml:135:4:SUM_BINSEQUENCE_UBOUND_SHARP:0", {miz|forall s m n.
    sum (m,n) (\i. if s i then inv (&2 pow i) else &0) <=
    &2 / &2 pow m - &2 / &2 pow (m + n)
proof
  let s be num->bool;
  let m be num;
  sum (m,0) (\i. if s i then inv (&2 pow i) else &0) <=
  &2 / &2 pow m - &2 / &2 pow (m + 0) [base]
  proof
    &0 <= &2 / &2 pow m - &2 / &2 pow (m + 0) [sufficient] by REWRITE_TAC [ADD_CLAUSES; REAL_SUB_REFL; REAL_LE_REFL];
  qed by REWRITE_TAC [sum], sufficient;
  now [step]
    let n be num;
    assume sum (m,n) (\i. if s i then inv (&2 pow i) else &0) <=
    &2 / &2 pow m - &2 / &2 pow (m + n) [hyp];
    thus sum (m,SUC n) (\i. if s i then inv (&2 pow i) else &0) <=
    &2 / &2 pow m - &2 / &2 pow (m + SUC n)
    proof
      &2 / &2 pow m - &2 / &2 pow (m + n) + inv (&2 pow (m + n)) <=
      &2 / &2 pow m - &2 / &2 pow SUC (m + n) [sufficient6] by (REWRITE_TAC [real_pow; real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);
      sum (m,n) (\i. if s i then inv (&2 pow i) else &0) +
      inv (&2 pow (m + n)) <=
      &2 / &2 pow m - &2 / &2 pow SUC (m + n) [sufficient5] by FIRST_X_ASSUM
        ((o) MATCH_MP_TAC
           (MATCH_MP
              (REAL_ARITH (parse_term "x <= a ==> a + y <= b ==> x + y <= b")))), hyp, sufficient6;
      &0 <= inv (&2 pow (m + n)) /\
      sum (m,n) (\i. if s i then inv (&2 pow i) else &0) +
      inv (&2 pow (m + n)) <=
      &2 / &2 pow m - &2 / &2 pow SUC (m + n) [sufficient4] by SIMP_TAC [REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS], hyp, sufficient5;
      sum (m,n) (\i. if s i then inv (&2 pow i) else &0) +
      (if s (m + n) then inv (&2 pow (m + n)) else &0) <=
      &2 / &2 pow m - &2 / &2 pow SUC (m + n) [sufficient3] by MATCH_MP_TAC
        (REAL_ARITH
           (parse_term "&0 <= y /\\ x + y <= a ==> x + (if b then y else &0) <= a")), hyp, sufficient4;
      sum (m,n) (\i. if s i then inv (&2 pow i) else &0) +
      (if s (m + n) then inv (&2 pow (m + n)) else &0) <=
      &2 / &2 pow m - &2 / &2 pow (m + SUC n) [sufficient2] by REWRITE_TAC [ADD_CLAUSES; REAL_SUB_REFL; REAL_LE_REFL], sufficient3;
    qed by REWRITE_TAC [sum], sufficient2;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let SUMMABLE_BINSEQUENCE = Miz3_inline.prove
 (`!s. summable (\i. if s(i) then inv(&2 pow i) else &0)`,
  ("@binding:100/realsuncountable.ml:147:4:SUMMABLE_BINSEQUENCE:0", {miz|forall s. summable (\i. if s i then inv (&2 pow i) else &0)
proof
  let s be num->bool;
  convergent (\n. sum (0,n) (\i. if s i then inv (&2 pow i) else &0)) [sufficient]
  proof
    bounded (mr1,(>=))
    (\n. sum (0,n) (\i. if s i then inv (&2 pow i) else &0)) /\
    (forall m n.
         m >= n
         ==> (\n. sum (0,n) (\i. if s i then inv (&2 pow i) else &0)) m >=
             (\n. sum (0,n) (\i. if s i then inv (&2 pow i) else &0)) n) [sufficient2]
    proof
      (exists k N.
           N >= N /\
           (forall n.
                n >= N
                ==> abs (sum (0,n) (\i. if s i then inv (&2 pow i) else &0)) <
                    k)) /\
      (forall m n.
           m >= n
           ==> sum (0,m) (\i. if s i then inv (&2 pow i) else &0) >=
               sum (0,n) (\i. if s i then inv (&2 pow i) else &0)) [sufficient3]
      proof
        thus exists k N.
            N >= N /\
            (forall n.
                 n >= N
                 ==> abs (sum (0,n) (\i. if s i then inv (&2 pow i) else &0)) <
                     k)
        proof
          0 >= 0 /\
          (forall n.
               n >= 0
               ==> abs (sum (0,n) (\i. if s i then inv (&2 pow i) else &0)) < &2) [sufficient8]
          proof
            forall n. abs (sum (0,n) (\i. if s i then inv (&2 pow i) else &0)) < &2 [sufficient9]
            proof
              let n be num;
              &2 - &2 / &2 pow n < &2 [sufficient12] by (REWRITE_TAC [REAL_ARITH (parse_term "a - x < a <=> &0 < x")] THEN SIMP_TAC [REAL_LT_DIV; REAL_POW_LT; REAL_OF_NUM_LT; ARITH]);
              &0 <= sum (0,n) (\i. if s i then inv (&2 pow i) else &0) /\
              &2 / &2 pow 0 - &2 / &2 pow (0 + n) < &2 [sufficient11] by REWRITE_TAC [SUM_BINSEQUENCE_LBOUND; real_pow; REAL_DIV_1; ADD_CLAUSES], sufficient12;
              sum (0,n) (\i. if s i then inv (&2 pow i) else &0) <=
              &2 / &2 pow 0 - &2 / &2 pow (0 + n)
              ==> abs (sum (0,n) (\i. if s i then inv (&2 pow i) else &0)) < &2 [sufficient10] by MATCH_MP_TAC
                (REAL_ARITH (parse_term "&0 <= x /\\ a < b ==> x <= a ==> abs x < b")), sufficient11;
            qed by MP_TAC
              (SPECL [parse_term "s:num->bool"; parse_term "0"; parse_term "n:num"]
                 SUM_BINSEQUENCE_UBOUND_SHARP), sufficient10;
          qed by REWRITE_TAC [GE; LE_0; LE_REFL], sufficient9;
        qed by MAP_EVERY EXISTS_TAC [parse_term "&2"; parse_term "0"], sufficient8;
        thus forall m n.
            m >= n
            ==> sum (0,m) (\i. if s i then inv (&2 pow i) else &0) >=
                sum (0,n) (\i. if s i then inv (&2 pow i) else &0)
        proof
          let m be num;
          let n be num;
          (exists d. m = n + d)
          ==> sum (0,m) (\i. if s i then inv (&2 pow i) else &0) >=
              sum (0,n) (\i. if s i then inv (&2 pow i) else &0) [sufficient4]
          proof
            now [sufficient5]
              let d be num;
              thus sum (0,n + d) (\i. if s i then inv (&2 pow i) else &0) >=
              sum (0,n) (\i. if s i then inv (&2 pow i) else &0)
              proof
                &0 <= sum (0 + n,d) (\i. if s i then inv (&2 pow i) else &0) [sufficient7] by REWRITE_TAC [SUM_BINSEQUENCE_LBOUND];
                sum (0,n) (\i. if s i then inv (&2 pow i) else &0) +
                sum (0 + n,d) (\i. if s i then inv (&2 pow i) else &0) >=
                sum (0,n) (\i. if s i then inv (&2 pow i) else &0) [sufficient6] by MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= x ==> a + x >= a")), sufficient7;
              qed by REWRITE_TAC [GSYM SUM_SPLIT], sufficient6;
            end;
          qed by DISCH_THEN (CHOOSE_THEN SUBST1_TAC), sufficient5;
        qed by REWRITE_TAC [GE; LE_EXISTS], sufficient4;
      end;
    qed by REWRITE_TAC [MR1_BOUNDED], sufficient3;
  qed by MATCH_MP_TAC SEQ_ICONV, sufficient2;
qed by REWRITE_TAC [summable; sums; GSYM convergent], sufficient;
|miz}));;

let SUMS_BINSEQUENCE = Miz3_inline.prove
 (`!s. (\i. if s(i) then inv(&2 pow i) else &0) sums
       (suminf (\i. if s(i) then inv(&2 pow i) else &0))`,
  ("@binding:100/realsuncountable.ml:164:4:SUMS_BINSEQUENCE:0", {miz|!(s:num->bool). ((\i. if s i then inv (&2 pow i) else &0) sums
suminf (\i. if s i then inv (&2 pow i) else &0)) by SIMP_TAC [SUMMABLE_SUM; SUMMABLE_BINSEQUENCE];
|miz}));;

let SUM_BINSEQUENCE_UBOUND_LE = Miz3_inline.prove
 (`!s m n. sum(m,n) (\i. if s(i) then inv(&2 pow i) else &0) <= &2 / &2 pow m`,
  ("@binding:100/realsuncountable.ml:169:4:SUM_BINSEQUENCE_UBOUND_LE:0", {miz|forall s m n.
    sum (m,n) (\i. if s i then inv (&2 pow i) else &0) <= &2 / &2 pow m
proof
  (forall s m n.
       sum (m,n) (\i. if s i then inv (&2 pow i) else &0) <=
       &2 / &2 pow m - &2 / &2 pow (m + n))
  ==> (forall s m n.
           sum (m,n) (\i. if s i then inv (&2 pow i) else &0) <=
           &2 / &2 pow m) [sufficient]
  proof
    now [sufficient2]
      let n m be num;
      let s be num->bool;
      thus sum (m,n) (\i. if s i then inv (&2 pow i) else &0) <=
      &2 / &2 pow m - &2 / &2 pow (m + n)
      ==> sum (m,n) (\i. if s i then inv (&2 pow i) else &0) <= &2 / &2 pow m
      proof
        &0 <= &2 / &2 pow (m + n) [sufficient3] by SIMP_TAC [REAL_LE_DIV; REAL_POW_LE; REAL_POS];
      qed by MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= b ==> x <= a - b ==> x <= a")), sufficient3;
    end;
  qed by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient2;
qed by MP_TAC SUM_BINSEQUENCE_UBOUND_SHARP, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The main injection and hence main theorem.                                *)
(* ------------------------------------------------------------------------- *)

let SUMINF_INJ_LEMMA = Miz3_inline.prove
 (`!s t n. ~(s n) /\ t n /\
           (!m. m < n ==> (s(m) <=> t(m))) /\
           (!n. ?m. m >= n /\ ~(s m))
           ==> suminf(\n. if s n then inv (&2 pow n) else &0)
                < suminf(\n. if t n then inv (&2 pow n) else &0)`,
  ("@binding:100/realsuncountable.ml:180:4:SUMINF_INJ_LEMMA:0", {miz|forall s t n.
    ~s n /\
    t n /\
    (forall m. m < n ==> (s m <=> t m)) /\
    (forall n. exists m. m >= n /\ ~s m)
    ==> suminf (\n. if s n then inv (&2 pow n) else &0) <
        suminf (\n. if t n then inv (&2 pow n) else &0)
proof
  let s t be num->bool;
  let n be num;
  assume ~s n /\
  t n /\
  (forall m. m < n ==> (s m <=> t m)) /\
  (forall n. exists m. m >= n /\ ~s m) [hyp];
  ~s n [part] by MESON_TAC, hyp;
  t n [part2] by MESON_TAC, hyp;
  forall m. m < n ==> (s m <=> t m) [part3] by MESON_TAC, hyp;
  forall n. exists m. m >= n /\ ~s m [part4] by MESON_TAC, hyp;
  exists y.
      suminf (\n. if s n then inv (&2 pow n) else &0) < y /\
      y <= suminf (\n. if t n then inv (&2 pow n) else &0) [sufficient]
  proof
    take sum (0,n + 1) (\n. if t n then inv (&2 pow n) else &0);
    thus suminf (\n. if s n then inv (&2 pow n) else &0) <
    sum (0,n + 1) (\n. if t n then inv (&2 pow n) else &0)
    proof
      suminf (\n. if s n then inv (&2 pow n) else &0) <
      sum (0,n) (\n. if t n then inv (&2 pow n) else &0) + inv (&2 pow n) [sufficient8]
      proof
        (exists m. m >= n + 1 /\ ~s m)
        ==> suminf (\n. if s n then inv (&2 pow n) else &0) <
            sum (0,n) (\n. if t n then inv (&2 pow n) else &0) + inv (&2 pow n) [sufficient9]
        proof
          (exists m. n + 1 <= m /\ ~s m)
          ==> suminf (\n. if s n then inv (&2 pow n) else &0) <
              sum (0,n) (\n. if t n then inv (&2 pow n) else &0) + inv (&2 pow n) [sufficient10]
          proof
            now [sufficient11]
              let m be num;
              assume n + 1 <= m [hyp2];
              assume ~s m [hyp3];
              thus suminf (\n. if s n then inv (&2 pow n) else &0) <
              sum (0,n) (\n. if t n then inv (&2 pow n) else &0) + inv (&2 pow n)
              proof
                exists y.
                    suminf (\n. if s n then inv (&2 pow n) else &0) <= y /\
                    y <
                    sum (0,n) (\n. if t n then inv (&2 pow n) else &0) + inv (&2 pow n) [sufficient12]
                proof
                  take sum (0,m) (\n. if s n then inv (&2 pow n) else &0) + inv (&2 pow m);
                  thus suminf (\n. if s n then inv (&2 pow n) else &0) <=
                  sum (0,m) (\n. if s n then inv (&2 pow n) else &0) + inv (&2 pow m)
                  proof
                    exists f g.
                        f tends_num_real suminf (\n. if s n then inv (&2 pow n) else &0) /\
                        g tends_num_real
                        sum (0,m) (\n. if s n then inv (&2 pow n) else &0) + inv (&2 pow m) /\
                        (exists N. forall n. n >= N ==> f n <= g n) [sufficient23]
                    proof
                      (\n. sum (0,n) (\n. if s n then inv (&2 pow n) else &0)) tends_num_real
                      suminf (\n. if s n then inv (&2 pow n) else &0) /\
                      (\k.
                           sum (0,m) (\n. if s n then inv (&2 pow n) else &0) +
                           inv (&2 pow m)) tends_num_real
                      sum (0,m) (\n. if s n then inv (&2 pow n) else &0) + inv (&2 pow m) /\
                      (exists N.
                           forall n.
                               n >= N
                               ==> (\n. sum (0,n) (\n. if s n then inv (&2 pow n) else &0)) n <=
                                   (\k.
                                        sum (0,m) (\n. if s n then inv (&2 pow n) else &0) +
                                        inv (&2 pow m))
                                   n) [sufficient24]
                      proof
                        exists N.
                            forall n.
                                n >= N
                                ==> sum (0,n) (\n. if s n then inv (&2 pow n) else &0) <=
                                    sum (0,m) (\n. if s n then inv (&2 pow n) else &0) +
                                    inv (&2 pow m) [sufficient25]
                        proof
                          take m;
                          forall n.
                              m <= n
                              ==> sum (0,n) (\n. if s n then inv (&2 pow n) else &0) <=
                                  sum (0,m) (\n. if s n then inv (&2 pow n) else &0) +
                                  inv (&2 pow m) [sufficient26]
                          proof
                            now [sufficient27]
                              let r be num;
                              thus m <= r
                              ==> sum (0,r) (\n. if s n then inv (&2 pow n) else &0) <=
                                  sum (0,m) (\n. if s n then inv (&2 pow n) else &0) + inv (&2 pow m)
                              proof
                                (exists d. r = m + d)
                                ==> sum (0,r) (\n. if s n then inv (&2 pow n) else &0) <=
                                    sum (0,m) (\n. if s n then inv (&2 pow n) else &0) + inv (&2 pow m) [sufficient28]
                                proof
                                  now [sufficient29]
                                    let p be num;
                                    thus sum (0,m + p) (\n. if s n then inv (&2 pow n) else &0) <=
                                    sum (0,m) (\n. if s n then inv (&2 pow n) else &0) + inv (&2 pow m)
                                    proof
                                      sum (m,p) (\n. if s n then inv (&2 pow n) else &0) <= inv (&2 pow m) [sufficient30]
                                      proof
                                        sum (m,0) (\n. if s n then inv (&2 pow n) else &0) <= inv (&2 pow m) [first] by SIMP_TAC [sum; REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS];
                                        sum (m,1 + PRE p) (\n. if s n then inv (&2 pow n) else &0) <=
                                        inv (&2 pow m) [second]
                                        proof
                                          sum (m,1) (\n. if s n then inv (&2 pow n) else &0) +
                                          sum (m + 1,PRE p) (\n. if s n then inv (&2 pow n) else &0) <=
                                          inv (&2 pow m) [sufficient31]
                                          proof
                                            sum (m + 1,PRE p) (\n. if s n then inv (&2 pow n) else &0) <=
                                            inv (&2 pow m) [sufficient32]
                                            proof
                                              exists y.
                                                  sum (m + 1,PRE p) (\n. if s n then inv (&2 pow n) else &0) <= y /\
                                                  y <= inv (&2 pow m) [sufficient33]
                                              proof
                                                take &2 / &2 pow (m + 1);
                                                &2 / &2 pow (m + 1) <= inv (&2 pow m) [sufficient34] by (REWRITE_TAC [REAL_POW_ADD; REAL_POW_1] THEN CONV_TAC REAL_FIELD), part, part2, part3, hyp2, hyp3;
                                              qed by REWRITE_TAC [SUM_BINSEQUENCE_UBOUND_LE], sufficient34;
                                            qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient33;
                                          qed by ASM_REWRITE_TAC [SUM_1; REAL_ADD_LID], part, part2, part3, hyp2, hyp3, sufficient32;
                                        qed by ONCE_REWRITE_TAC [GSYM SUM_SPLIT], part, part2, part3, hyp2, hyp3, sufficient31;
                                      qed by DISJ_CASES_THEN SUBST_ALL_TAC
                                        (ARITH_RULE (parse_term "p = 0 \\/ p = 1 + PRE p")), part, part2, part3, hyp2, hyp3, first, second;
                                    qed by REWRITE_TAC [GSYM SUM_SPLIT; REAL_LE_LADD; ADD_CLAUSES], sufficient30;
                                  end;
                                qed by DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") SUBST_ALL_TAC), part, part2, part3, hyp2, hyp3, sufficient29;
                              qed by REWRITE_TAC [LE_EXISTS], sufficient28;
                            end;
                          qed by X_GEN_TAC (parse_term "r:num"), part, part2, part3, hyp2, hyp3, sufficient27;
                        qed by REWRITE_TAC [GE; LE_REFL], sufficient26;
                      qed by REWRITE_TAC [SEQ_CONST; GSYM sums; SUMS_BINSEQUENCE], sufficient25;
                    qed by MAP_EVERY EXISTS_TAC
                      [parse_term "\\n:num. sum(0,n) (\\n. if s n then inv (&2 pow n) else &0)";
                      parse_term
                        "\\k:num. sum(0,m) (\\n. if s n then inv(&2 pow n) else &0) +\n               inv(&2 pow m)"], part, part2, part3, hyp2, hyp3, sufficient24;
                  qed by MATCH_MP_TAC SEQ_LE, sufficient23;
                  thus sum (0,m) (\n. if s n then inv (&2 pow n) else &0) + inv (&2 pow m) <
                  sum (0,n) (\n. if t n then inv (&2 pow n) else &0) + inv (&2 pow n)
                  proof
                    (exists d. m = (n + 1) + d)
                    ==> sum (0,m) (\n. if s n then inv (&2 pow n) else &0) + inv (&2 pow m) <
                        sum (0,n) (\n. if t n then inv (&2 pow n) else &0) + inv (&2 pow n) [sufficient13]
                    proof
                      now [sufficient14]
                        let r be num;
                        assume ~s ((n + 1) + r) [hyp4];
                        thus sum (0,(n + 1) + r) (\n. if s n then inv (&2 pow n) else &0) +
                        inv (&2 pow ((n + 1) + r)) <
                        sum (0,n) (\n. if t n then inv (&2 pow n) else &0) + inv (&2 pow n)
                        proof
                          ((sum (0,n) (\n. if s n then inv (&2 pow n) else &0) +
                            sum (0 + n,1) (\n. if s n then inv (&2 pow n) else &0)) +
                           sum (0 + n + 1,r) (\n. if s n then inv (&2 pow n) else &0)) +
                          inv (&2 pow ((n + 1) + r)) <
                          sum (0,n) (\n. if t n then inv (&2 pow n) else &0) + inv (&2 pow n) [sufficient15]
                          proof
                            (sum (0,n) (\n. if s n then inv (&2 pow n) else &0) +
                             sum (n + 1,r) (\n. if s n then inv (&2 pow n) else &0)) +
                            inv (&2 pow ((n + 1) + r)) <
                            sum (0,n) (\n. if t n then inv (&2 pow n) else &0) + inv (&2 pow n) [sufficient16]
                            proof
                              sum (0,n) (\n. if s n then inv (&2 pow n) else &0) =
                              sum (0,n) (\n. if t n then inv (&2 pow n) else &0) /\
                              sum (n + 1,r) (\n. if s n then inv (&2 pow n) else &0) <
                              inv (&2 pow n) - inv (&2 pow ((n + 1) + r)) [sufficient17]
                              proof
                                thus sum (0,n) (\n. if s n then inv (&2 pow n) else &0) =
                                sum (0,n) (\n. if t n then inv (&2 pow n) else &0)
                                proof
                                  forall r.
                                      0 <= r /\ r < n + 0
                                      ==> (\n. if s n then inv (&2 pow n) else &0) r =
                                          (\n. if t n then inv (&2 pow n) else &0) r [sufficient22] by ASM_SIMP_TAC [LE_0; ADD_CLAUSES], part3;
                                qed by MATCH_MP_TAC SUM_EQ, sufficient22;
                                thus sum (n + 1,r) (\n. if s n then inv (&2 pow n) else &0) <
                                inv (&2 pow n) - inv (&2 pow ((n + 1) + r))
                                proof
                                  exists y.
                                      sum (n + 1,r) (\n. if s n then inv (&2 pow n) else &0) <= y /\
                                      y < inv (&2 pow n) - inv (&2 pow ((n + 1) + r)) [sufficient18]
                                  proof
                                    take &2 / &2 pow (n + 1) - &2 / &2 pow ((n + 1) + r);
                                    &2 / &2 pow (n + 1) - &2 / &2 pow ((n + 1) + r) <
                                    inv (&2 pow n) - inv (&2 pow ((n + 1) + r)) [sufficient19]
                                    proof
                                      &2 / &2 pow (n + 1) = inv (&2 pow n) /\
                                      inv (&2 pow ((n + 1) + r)) < &2 / &2 pow ((n + 1) + r) [sufficient20]
                                      proof
                                        thus &2 / &2 pow (n + 1) = inv (&2 pow n) by (REWRITE_TAC [REAL_POW_ADD; REAL_POW_1] THEN CONV_TAC REAL_FIELD), part, part2, part3, hyp4;
                                        thus inv (&2 pow ((n + 1) + r)) < &2 / &2 pow ((n + 1) + r)
                                        proof
                                          &0 < inv (&2 pow ((n + 1) + r)) [sufficient21] by SIMP_TAC [REAL_LT_INV_EQ; REAL_POW_LT; REAL_OF_NUM_LT; ARITH];
                                        qed by MATCH_MP_TAC (REAL_FIELD (parse_term "&0 < inv(x) ==> inv(x) < &2 / x")), sufficient21;
                                      end;
                                    qed by MATCH_MP_TAC (REAL_ARITH (parse_term "a = b /\\ d < c ==> a - c < b - d")), sufficient20;
                                  qed by REWRITE_TAC [SUM_BINSEQUENCE_UBOUND_SHARP], sufficient19;
                                qed by MATCH_MP_TAC REAL_LET_TRANS, sufficient18;
                              end;
                            qed by MATCH_MP_TAC
                              (REAL_ARITH (parse_term "a = b /\\ c < e - d ==> (a + c) + d < b + e")), part, part2, part3, hyp4, sufficient17;
                          qed by ASM_REWRITE_TAC [ADD_CLAUSES; SUM_1; REAL_ADD_RID], part, part2, part3, hyp4, sufficient16;
                        qed by REWRITE_TAC [GSYM SUM_SPLIT], sufficient15;
                      end;
                    qed by DISCH_THEN (X_CHOOSE_THEN (parse_term "r:num") SUBST_ALL_TAC), part, part2, part3, hyp3, sufficient14;
                  qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [LE_EXISTS])), part, part2, part3, hyp2, hyp3, sufficient13;
                end;
              qed by MATCH_MP_TAC REAL_LET_TRANS, sufficient12;
            end;
          qed by DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") STRIP_ASSUME_TAC), part, part2, part3, sufficient11;
        qed by REWRITE_TAC [GE], sufficient10;
      qed by UNDISCH_THEN (parse_term "!n:num. ?m. m >= n /\\ ~s m")
        ((o) MP_TAC (SPEC (parse_term "n + 1"))), part, part2, part3, part4, sufficient9;
    qed by ASM_REWRITE_TAC [GSYM SUM_SPLIT; SUM_1; ADD_CLAUSES], part, part2, part3, part4, sufficient8;
    thus sum (0,n + 1) (\n. if t n then inv (&2 pow n) else &0) <=
    suminf (\n. if t n then inv (&2 pow n) else &0)
    proof
      exists f g.
          f tends_num_real
          sum (0,n + 1) (\n. if t n then inv (&2 pow n) else &0) /\
          g tends_num_real suminf (\n. if t n then inv (&2 pow n) else &0) /\
          (exists N. forall n. n >= N ==> f n <= g n) [sufficient2]
      proof
        (\k. sum (0,n + 1) (\n. if t n then inv (&2 pow n) else &0)) tends_num_real
        sum (0,n + 1) (\n. if t n then inv (&2 pow n) else &0) /\
        (\n. sum (0,n) (\n. if t n then inv (&2 pow n) else &0)) tends_num_real
        suminf (\n. if t n then inv (&2 pow n) else &0) /\
        (exists N.
             forall n'.
                 n' >= N
                 ==> (\k.
                          sum (0,n + 1)
                          (\n. if t n then inv (&2 pow n) else &0))
                     n' <=
                     (\n. sum (0,n) (\n. if t n then inv (&2 pow n) else &0))
                     n') [sufficient3]
        proof
          exists N.
              forall n'.
                  n' >= N
                  ==> sum (0,n + 1) (\n. if t n then inv (&2 pow n) else &0) <=
                      sum (0,n') (\n. if t n then inv (&2 pow n) else &0) [sufficient4]
          proof
            take n + 1;
            now [sufficient5]
              let m be num;
              thus m >= n + 1
              ==> sum (0,n + 1) (\n. if t n then inv (&2 pow n) else &0) <=
                  sum (0,m) (\n. if t n then inv (&2 pow n) else &0)
              proof
                (exists d. m = (n + 1) + d)
                ==> sum (0,n + 1) (\n. if t n then inv (&2 pow n) else &0) <=
                    sum (0,m) (\n. if t n then inv (&2 pow n) else &0) [sufficient6]
                proof
                  now [sufficient7]
                    let d be num;
                    thus sum (0,n + 1) (\n. if t n then inv (&2 pow n) else &0) <=
                    sum (0,(n + 1) + d) (\n. if t n then inv (&2 pow n) else &0) by (REWRITE_TAC [GSYM ADD1] THEN REWRITE_TAC [GSYM SUM_SPLIT; REAL_LE_ADDR; SUM_BINSEQUENCE_LBOUND]), part, part2, part3, part4;
                  end;
                qed by DISCH_THEN (CHOOSE_THEN SUBST1_TAC), part, part2, part3, part4, sufficient7;
              qed by REWRITE_TAC [GE; LE_EXISTS], sufficient6;
            end;
          qed by X_GEN_TAC (parse_term "m:num"), part, part2, part3, part4, sufficient5;
        qed by REWRITE_TAC [SEQ_CONST; GSYM sums; SUMS_BINSEQUENCE], sufficient4;
      qed by MAP_EVERY EXISTS_TAC
        [parse_term "\\k:num. sum(0,n+1) (\\n. if t n then inv (&2 pow n) else &0)";
        parse_term "\\n:num. sum(0,n) (\\n. if t n then inv (&2 pow n) else &0)"], part, part2, part3, part4, sufficient3;
    qed by MATCH_MP_TAC SEQ_LE, sufficient2;
  end;
qed by MATCH_MP_TAC REAL_LTE_TRANS, sufficient;
|miz}));;

let UNCOUNTABLE_REALS = Miz3_inline.prove
 (`~countable(UNIV:real->bool)`,
  ("@binding:100/realsuncountable.ml:237:4:UNCOUNTABLE_REALS:0", {miz|~countable (:real)
proof
  ~countable canonical ==> ~countable (:real) [sufficient]
  proof
    countable (:real) ==> countable canonical [sufficient2]
    proof
      (:real) <=_c (:num) ==> canonical <=_c (:num) [sufficient3]
      proof
        assume (:real) <=_c (:num) [hyp];
        canonical <=_c (:real) /\ (:real) <=_c (:num) [sufficient4]
        proof
          canonical <=_c (:real) [sufficient5]
          proof
            canonical <=_c (:real) [sufficient6]
            proof
              exists f.
                  (forall x. x IN canonical ==> f x IN (:real)) /\
                  (forall x y.
                       x IN canonical /\ y IN canonical /\ f x = f y ==> x = y) [sufficient7]
              proof
                take \s. suminf (\n. if s n then inv (&2 pow n) else &0);
                forall x y.
                    x IN canonical /\
                    y IN canonical /\
                    suminf (\n. if x n then inv (&2 pow n) else &0) =
                    suminf (\n. if y n then inv (&2 pow n) else &0)
                    ==> x = y [sufficient8]
                proof
                  now [sufficient9]
                    let s t be num->bool;
                    thus s IN canonical /\
                    t IN canonical /\
                    suminf (\n. if s n then inv (&2 pow n) else &0) =
                    suminf (\n. if t n then inv (&2 pow n) else &0)
                    ==> s = t
                    proof
                      (forall n. exists m. m >= n /\ ~s m) /\
                      (forall n. exists m. m >= n /\ ~t m) /\
                      suminf (\n. if s n then inv (&2 pow n) else &0) =
                      suminf (\n. if t n then inv (&2 pow n) else &0)
                      ==> s = t [sufficient10]
                      proof
                        assume (forall n. exists m. m >= n /\ ~s m) /\
                        (forall n. exists m. m >= n /\ ~t m) /\
                        suminf (\n. if s n then inv (&2 pow n) else &0) =
                        suminf (\n. if t n then inv (&2 pow n) else &0) [hyp2];
                        forall n. exists m. m >= n /\ ~s m [part] by MESON_TAC, hyp2;
                        forall n. exists m. m >= n /\ ~t m [part2] by MESON_TAC, hyp2;
                        suminf (\n. if s n then inv (&2 pow n) else &0) =
                        suminf (\n. if t n then inv (&2 pow n) else &0) [part3] by MESON_TAC, hyp2;
                        forall x. s x <=> t x [sufficient11]
                        proof
                          ~(exists x. ~(s x <=> t x)) [sufficient12]
                          proof
                            ~(~(s (minimal x. ~(s x <=> t x)) <=> t (minimal x. ~(s x <=> t x))) /\
                              (forall m. m < (minimal x. ~(s x <=> t x)) ==> ~ ~(s m <=> t m))) [sufficient13]
                            proof
                              now [sufficient14]
                                let n be num;
                                assume (minimal x. ~(s x <=> t x)) = n [hyp3];
                                thus ~(~(s n <=> t n) /\ (forall m. m < n ==> ~ ~(s m <=> t m)))
                                proof
                                  ~(~(s n <=> t n) /\ (forall m. m < n ==> ~ ~(s m <=> t m))) [sufficient15]
                                  proof
                                    cases;
                                    suppose t n [case_hyp];
                                      ~(~s n /\ (forall m. m < n ==> (s m <=> t m))) [sufficient16]
                                      proof
                                        now [sufficient17]
                                          assume ~s n [hyp4];
                                          assume forall m. m < n ==> (s m <=> t m) [hyp5];
                                          thus false
                                          proof
                                            exists n.
                                                ~s n /\
                                                t n /\
                                                (forall m. m < n ==> (s m <=> t m)) /\
                                                (forall n. exists m. m >= n /\ ~s m) [sufficient20] by ASM_MESON_TAC [], part, part2, case_hyp, hyp4, hyp5;
                                            suminf (\n. if s n then inv (&2 pow n) else &0) <
                                            suminf (\n. if t n then inv (&2 pow n) else &0) [sufficient19] by MATCH_MP_TAC SUMINF_INJ_LEMMA, sufficient20;
                                            suminf (\n. if t n then inv (&2 pow n) else &0) =
                                            suminf (\n. if s n then inv (&2 pow n) else &0)
                                            ==> false [sufficient18] by MATCH_MP_TAC (REAL_ARITH (parse_term "b < a ==> a = b ==> F")), sufficient19;
                                          qed by FIRST_X_ASSUM ((o) MP_TAC SYM), part, part2, part3, case_hyp, hyp4, hyp5, sufficient18;
                                        end;
                                      qed by STRIP_TAC, part, part2, part3, case_hyp, sufficient17;
                                    qed by ASM_REWRITE_TAC [], part, part2, part3, case_hyp, sufficient16;
                                    suppose ~t n [case_hyp2];
                                      ~(s n /\ (forall m. m < n ==> (s m <=> t m))) [sufficient21]
                                      proof
                                        now [sufficient22]
                                          assume s n [hyp6];
                                          assume forall m. m < n ==> (s m <=> t m) [hyp7];
                                          thus false
                                          proof
                                            exists n.
                                                ~t n /\
                                                s n /\
                                                (forall m. m < n ==> (t m <=> s m)) /\
                                                (forall n. exists m. m >= n /\ ~t m) [sufficient25] by ASM_MESON_TAC [], part, part2, case_hyp2, hyp6, hyp7;
                                            suminf (\n. if t n then inv (&2 pow n) else &0) <
                                            suminf (\n. if s n then inv (&2 pow n) else &0) [sufficient24] by MATCH_MP_TAC SUMINF_INJ_LEMMA, sufficient25;
                                            suminf (\n. if t n then inv (&2 pow n) else &0) =
                                            suminf (\n. if s n then inv (&2 pow n) else &0)
                                            ==> false [sufficient23] by MATCH_MP_TAC (REAL_ARITH (parse_term "a < b ==> a = b ==> F")), sufficient24;
                                          qed by FIRST_X_ASSUM ((o) MP_TAC SYM), part, part2, part3, case_hyp2, hyp6, hyp7, sufficient23;
                                        end;
                                      qed by STRIP_TAC, part, part2, part3, case_hyp2, sufficient22;
                                    qed by ASM_REWRITE_TAC [], part, part2, part3, case_hyp2, sufficient21;
                                  end;
                                qed by FIRST_X_ASSUM ((o) (K ALL_TAC) (check ((o) ((o) is_var rhs) concl))), part, part2, part3, hyp3, sufficient15;
                              end;
                            qed by ABBREV_TAC (parse_term "n = minimal x. ~(s x <=> t x)"), part, part2, part3, sufficient14;
                          qed by ONCE_REWRITE_TAC [MINIMAL], part, part2, part3, sufficient13;
                        qed by GEN_REWRITE_TAC I [MESON [] (parse_term "(!x. P x) <=> ~(?x. ~P x)")], part, part2, part3, sufficient12;
                      qed by REWRITE_TAC [FUN_EQ_THM], sufficient11;
                    qed by REWRITE_TAC [canonical; IN_ELIM_THM], sufficient10;
                  end;
                qed by MAP_EVERY X_GEN_TAC [parse_term "s:num->bool"; parse_term "t:num->bool"], sufficient9;
              qed by REWRITE_TAC [IN_UNIV], sufficient8;
            qed by REWRITE_TAC [le_c], sufficient7;
          qed by POP_ASSUM (K ALL_TAC), hyp, sufficient6;
        qed by ASM_REWRITE_TAC [], hyp, sufficient5;
      qed by TRANS_TAC CARD_LE_TRANS (parse_term "UNIV:real->bool"), hyp, sufficient4;
    qed by REWRITE_TAC [countable], sufficient3;
  qed by REWRITE_TAC [CONTRAPOS_THM], sufficient2;
qed by MP_TAC UNCOUNTABLE_CANONICAL, sufficient;
|miz}));;

(* ========================================================================= *)
(* Euclidean GCD algorithm.                                                  *)
(* ========================================================================= *)

needs "Library/prime.ml";;

let egcd = define
 `egcd(m,n) = if m = 0 then n
              else if n = 0 then m
              else if m <= n then egcd(m,n - m)
              else egcd(m - n,n)`;;

(* ------------------------------------------------------------------------- *)
(* Main theorems.                                                            *)
(* ------------------------------------------------------------------------- *)

let EGCD_INVARIANT = Miz3_inline.prove
 (`!m n d. d divides egcd(m,n) <=> d divides m /\ d divides n`,
  ("@binding:100/gcd.ml:17:4:EGCD_INVARIANT:0", {miz|!(m:num) (n:num) (d:num).
    (num_divides:num->num->bool) (d:num)
    ((egcd:num#num->num) ((m:num),(n:num))) =
    ((num_divides:num->num->bool) (d:num) (m:num) /\
     (num_divides:num->num->bool) (d:num) (n:num)) [1]
proof
  let m be num;
  !(n:num) (d:num).
      (num_divides:num->num->bool) (d:num)
      ((egcd:num#num->num) ((m:num),(n:num))) =
      ((num_divides:num->num->bool) (d:num) (m:num) /\
       (num_divides:num->num->bool) (d:num) (n:num)) [2]
  proof
    let n be num;
    (!(m'':num) (n':num).
         (m'':num) + (n':num) < (m:num) + (n:num)
         ==> (!(d:num).
                  (num_divides:num->num->bool) (d:num)
                  ((egcd:num#num->num) ((m'':num),(n':num))) =
                  ((num_divides:num->num->bool) (d:num) (m'':num) /\
                   (num_divides:num->num->bool) (d:num) (n':num))))
    ==> (!(d:num).
             (num_divides:num->num->bool) (d:num)
             ((egcd:num#num->num) ((m:num),(n:num))) =
             ((num_divides:num->num->bool) (d:num) (m:num) /\
              (num_divides:num->num->bool) (d:num) (n:num))) [3]
    proof
      assume !(m'':num) (n':num).
                 (m'':num) + (n':num) < (m:num) + (n:num)
                 ==> (!(d:num).
                          (num_divides:num->num->bool) (d:num)
                          ((egcd:num#num->num) ((m'':num),(n':num))) =
                          ((num_divides:num->num->bool) (d:num)
                           (m'':num) /\
                           (num_divides:num->num->bool) (d:num)
                           (n':num))) [4];
      !(d:num).
          (num_divides:num->num->bool) (d:num)
          ((egcd:num#num->num) ((m:num),(n:num))) =
          ((num_divides:num->num->bool) (d:num) (m:num) /\
           (num_divides:num->num->bool) (d:num) (n:num)) [5]
      proof
        let d be num;
        (m:num) = 0
        ==> (num_divides:num->num->bool) (d:num)
            (if (m:num) = 0
             then (n:num)
             else if (n:num) = 0
                  then (m:num)
                  else if (m:num) <= (n:num)
                       then (egcd:num#num->num)
                            ((m:num),(n:num) - (m:num))
                       else (egcd:num#num->num)
                            ((m:num) - (n:num),(n:num))) =
            ((num_divides:num->num->bool) (d:num) (m:num) /\
             (num_divides:num->num->bool) (d:num) (n:num)) [6]
        proof
          assume (m:num) = 0 [7];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [DIVIDES_0]),4,7;
        ~((m:num) = 0)
        ==> (num_divides:num->num->bool) (d:num)
            (if (m:num) = 0
             then (n:num)
             else if (n:num) = 0
                  then (m:num)
                  else if (m:num) <= (n:num)
                       then (egcd:num#num->num)
                            ((m:num),(n:num) - (m:num))
                       else (egcd:num#num->num)
                            ((m:num) - (n:num),(n:num))) =
            ((num_divides:num->num->bool) (d:num) (m:num) /\
             (num_divides:num->num->bool) (d:num) (n:num)) [8]
        proof
          assume ~((m:num) = 0) [9];
          (n:num) = 0
          ==> (num_divides:num->num->bool) (d:num)
              (if (n:num) = 0
               then (m:num)
               else if (m:num) <= (n:num)
                    then (egcd:num#num->num)
                         ((m:num),(n:num) - (m:num))
                    else (egcd:num#num->num)
                         ((m:num) - (n:num),(n:num))) =
              ((num_divides:num->num->bool) (d:num) (m:num) /\
               (num_divides:num->num->bool) (d:num) (n:num)) [10]
          proof
            assume (n:num) = 0 [11];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [DIVIDES_0]),4,9,11;
          ~((n:num) = 0)
          ==> (num_divides:num->num->bool) (d:num)
              (if (n:num) = 0
               then (m:num)
               else if (m:num) <= (n:num)
                    then (egcd:num#num->num)
                         ((m:num),(n:num) - (m:num))
                    else (egcd:num#num->num)
                         ((m:num) - (n:num),(n:num))) =
              ((num_divides:num->num->bool) (d:num) (m:num) /\
               (num_divides:num->num->bool) (d:num) (n:num)) [12]
          proof
            assume ~((n:num) = 0) [13];
            (m:num) <= (n:num)
            ==> (num_divides:num->num->bool) (d:num)
                ((egcd:num#num->num) ((m:num),(n:num) - (m:num))) =
                ((num_divides:num->num->bool) (d:num) (m:num) /\
                 (num_divides:num->num->bool) (d:num) (n:num)) [14]
            proof
              assume (m:num) <= (n:num) [15];
              (!(d:num).
                   (num_divides:num->num->bool) (d:num)
                   ((egcd:num#num->num) ((m:num),(n:num) - (m:num))) =
                   ((num_divides:num->num->bool) (d:num) (m:num) /\
                    (num_divides:num->num->bool) (d:num)
                    ((n:num) - (m:num))))
              ==> (num_divides:num->num->bool) (d:num)
                  ((egcd:num#num->num) ((m:num),(n:num) - (m:num))) =
                  ((num_divides:num->num->bool) (d:num) (m:num) /\
                   (num_divides:num->num->bool) (d:num) (n:num)) [16]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [DIVIDES_SUB; DIVIDES_ADD; SUB_ADD; LE_CASES]),9,13,15;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_
  (then_
     (W
        (fun (asl, w) ->
           FIRST_X_ASSUM
             (fun th ->
                MP_TAC
                  (PART_MATCH ((o) ((o) ((o) lhs snd) dest_forall) rand) th
                     (lhand w))))) ANTS_TAC) [ASM_ARITH_TAC; ALL_TAC]),4,9,13,15,16;
            ~((m:num) <= (n:num))
            ==> (num_divides:num->num->bool) (d:num)
                ((egcd:num#num->num) ((m:num) - (n:num),(n:num))) =
                ((num_divides:num->num->bool) (d:num) (m:num) /\
                 (num_divides:num->num->bool) (d:num) (n:num)) [17]
            proof
              assume ~((m:num) <= (n:num)) [18];
              (!(d:num).
                   (num_divides:num->num->bool) (d:num)
                   ((egcd:num#num->num) ((m:num) - (n:num),(n:num))) =
                   ((num_divides:num->num->bool) (d:num)
                    ((m:num) - (n:num)) /\
                    (num_divides:num->num->bool) (d:num) (n:num)))
              ==> (num_divides:num->num->bool) (d:num)
                  ((egcd:num#num->num) ((m:num) - (n:num),(n:num))) =
                  ((num_divides:num->num->bool) (d:num) (m:num) /\
                   (num_divides:num->num->bool) (d:num) (n:num)) [19]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [DIVIDES_SUB; DIVIDES_ADD; SUB_ADD; LE_CASES]),9,13,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_
  (then_
     (W
        (fun (asl, w) ->
           FIRST_X_ASSUM
             (fun th ->
                MP_TAC
                  (PART_MATCH ((o) ((o) ((o) lhs snd) dest_forall) rand) th
                     (lhand w))))) ANTS_TAC) [ASM_ARITH_TAC; ALL_TAC]),4,9,13,18,19;
            (num_divides:num->num->bool) (d:num)
            (if (m:num) <= (n:num)
             then (egcd:num#num->num) ((m:num),(n:num) - (m:num))
             else (egcd:num#num->num) ((m:num) - (n:num),(n:num))) =
            ((num_divides:num->num->bool) (d:num) (m:num) /\
             (num_divides:num->num->bool) (d:num) (n:num)) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),4,9,13,14,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_0]),4,9,13,20;
          (num_divides:num->num->bool) (d:num)
          (if (n:num) = 0
           then (m:num)
           else if (m:num) <= (n:num)
                then (egcd:num#num->num) ((m:num),(n:num) - (m:num))
                else (egcd:num#num->num) ((m:num) - (n:num),(n:num))) =
          ((num_divides:num->num->bool) (d:num) (m:num) /\
           (num_divides:num->num->bool) (d:num) (n:num)) [21]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),4,9,10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVIDES_0]),4,9,21;
        (num_divides:num->num->bool) (d:num)
        (if (m:num) = 0
         then (n:num)
         else if (n:num) = 0
              then (m:num)
              else if (m:num) <= (n:num)
                   then (egcd:num#num->num) ((m:num),(n:num) - (m:num))
                   else (egcd:num#num->num) ((m:num) - (n:num),(n:num))) =
        ((num_divides:num->num->bool) (d:num) (m:num) /\
         (num_divides:num->num->bool) (d:num) (n:num)) [22]
          by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "m = 0")),4,6,8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [egcd]),4,22;
    qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (WF_INDUCT_TAC (parse_term "m + n")),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence we get the proper behaviour, and it's equal to the real GCD.        *)
(* ------------------------------------------------------------------------- *)

let EGCD_GCD = Miz3_inline.prove
 (`!m n. egcd(m,n) = gcd(m,n)`,
  ("@binding:100/gcd.ml:33:4:EGCD_GCD:0", {miz|!(m:num) (n:num).
    (egcd:num#num->num) ((m:num),(n:num)) =
    (num_gcd:num#num->num) ((m:num),(n:num)) [1]
proof
  !(m:num) (n:num).
      ((num_divides:num->num->bool)
       ((egcd:num#num->num) ((m:num),(n:num)))
       (m:num) /\
       (num_divides:num->num->bool)
       ((egcd:num#num->num) ((m:num),(n:num)))
       (n:num)) /\
      (!(e:num).
           (num_divides:num->num->bool) (e:num) (m:num) /\
           (num_divides:num->num->bool) (e:num) (n:num)
           ==> (num_divides:num->num->bool) (e:num)
               ((egcd:num#num->num) ((m:num),(n:num)))) [2]
    by MESON_TAC [EGCD_INVARIANT; DIVIDES_REFL];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM GCD_UNIQUE]),2;
|miz}));;

let EGCD = Miz3_inline.prove
 (`!a b. (egcd (a,b) divides a /\ egcd (a,b) divides b) /\
         (!e. e divides a /\ e divides b ==> e divides egcd (a,b))`,
  ("@binding:100/gcd.ml:38:4:EGCD:0", {miz|!(a:num) (b:num).
    ((num_divides:num->num->bool)
     ((egcd:num#num->num) ((a:num),(b:num)))
     (a:num) /\
     (num_divides:num->num->bool)
     ((egcd:num#num->num) ((a:num),(b:num)))
     (b:num)) /\
    (!(e:num).
         (num_divides:num->num->bool) (e:num) (a:num) /\
         (num_divides:num->num->bool) (e:num) (b:num)
         ==> (num_divides:num->num->bool) (e:num)
             ((egcd:num#num->num) ((a:num),(b:num)))) [1] by REWRITE_TAC [EGCD_GCD; GCD];
|miz}));;

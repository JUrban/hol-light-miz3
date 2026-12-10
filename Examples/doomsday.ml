(* ========================================================================= *)
(* Formalization of Conway's Doomsday Algorithm by Claude Opus 4.6           *)
(* ========================================================================= *)

(* ========================================================================= *)
(* Part 1: Calendar primitives                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Leap year: a year is a leap year iff it is divisible by 4 but not 100,    *)
(* or divisible by 400.                                                      *)
(* ------------------------------------------------------------------------- *)

let leap_year = new_definition
 `leap_year y <=> (4 divides y /\ ~(100 divides y)) \/ 400 divides y`;;

(* Equivalent characterization using MOD                                     *)
let LEAP_YEAR_MOD = Miz3_inline.prove
 (`!y. leap_year y <=>
       y MOD 4 = 0 /\ ~(y MOD 100 = 0) \/ y MOD 400 = 0`,
  ("@binding:Examples/doomsday.ml:18:4:LEAP_YEAR_MOD:0", {miz|!(y:num).
    (leap_year:num->bool) (y:num) =
    ((y:num) MOD 4 = 0 /\ ~((y:num) MOD 100 = 0) \/
     (y:num) MOD 400 = 0) [1]
proof
  let y be num;
qed by REWRITE_TAC [leap_year; DIVIDES_MOD];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Days in each month                                                        *)
(* ------------------------------------------------------------------------- *)

let days_in_month = new_definition
 `days_in_month y m =
    if m = 1 then 31
    else if m = 2 then (if leap_year y then 29 else 28)
    else if m = 3 then 31
    else if m = 4 then 30
    else if m = 5 then 31
    else if m = 6 then 30
    else if m = 7 then 31
    else if m = 8 then 31
    else if m = 9 then 30
    else if m = 10 then 31
    else if m = 11 then 30
    else if m = 12 then 31
    else 0`;;

(* ------------------------------------------------------------------------- *)
(* Days in a year                                                            *)
(* ------------------------------------------------------------------------- *)

let days_in_year = new_definition
 `days_in_year y = if leap_year y then 366 else 365`;;

(* ------------------------------------------------------------------------- *)
(* Valid date predicate                                                      *)
(* ------------------------------------------------------------------------- *)

let valid_date = new_definition
 `valid_date (y,m,d) <=>
    1 <= m /\ m <= 12 /\ 1 <= d /\ d <= days_in_month y m`;;

(* ------------------------------------------------------------------------- *)
(* Concrete leap year evaluations                                            *)
(* ------------------------------------------------------------------------- *)

let LEAP_YEAR_2000 = Miz3_inline.prove
 (`leap_year 2000`,
  ("@binding:Examples/doomsday.ml:62:4:LEAP_YEAR_2000:0", {miz|(leap_year:num->bool) 2000 [1]
proof
  2000 MOD 4 = 0 /\ ~(2000 MOD 100 = 0) \/ 2000 MOD 400 = 0 [2]
    by CONV_TAC NUM_REDUCE_CONV;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEAP_YEAR_MOD]),2;
|miz}));;

let NOT_LEAP_YEAR_1900 = Miz3_inline.prove
 (`~(leap_year 1900)`,
  ("@binding:Examples/doomsday.ml:66:4:NOT_LEAP_YEAR_1900:0", {miz|~(leap_year:num->bool) 1900 [1]
proof
  ~(1900 MOD 4 = 0 /\ ~(1900 MOD 100 = 0) \/ 1900 MOD 400 = 0) [2]
    by CONV_TAC NUM_REDUCE_CONV;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEAP_YEAR_MOD]),2;
|miz}));;

let LEAP_YEAR_2024 = Miz3_inline.prove
 (`leap_year 2024`,
  ("@binding:Examples/doomsday.ml:70:4:LEAP_YEAR_2024:0", {miz|(leap_year:num->bool) 2024 [1]
proof
  2024 MOD 4 = 0 /\ ~(2024 MOD 100 = 0) \/ 2024 MOD 400 = 0 [2]
    by CONV_TAC NUM_REDUCE_CONV;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEAP_YEAR_MOD]),2;
|miz}));;

let NOT_LEAP_YEAR_2023 = Miz3_inline.prove
 (`~(leap_year 2023)`,
  ("@binding:Examples/doomsday.ml:74:4:NOT_LEAP_YEAR_2023:0", {miz|~(leap_year:num->bool) 2023 [1]
proof
  ~(2023 MOD 4 = 0 /\ ~(2023 MOD 100 = 0) \/ 2023 MOD 400 = 0) [2]
    by CONV_TAC NUM_REDUCE_CONV;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEAP_YEAR_MOD]),2;
|miz}));;

let NOT_LEAP_YEAR_2100 = Miz3_inline.prove
 (`~(leap_year 2100)`,
  ("@binding:Examples/doomsday.ml:78:4:NOT_LEAP_YEAR_2100:0", {miz|~(leap_year:num->bool) 2100 [1]
proof
  ~(2100 MOD 4 = 0 /\ ~(2100 MOD 100 = 0) \/ 2100 MOD 400 = 0) [2]
    by CONV_TAC NUM_REDUCE_CONV;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEAP_YEAR_MOD]),2;
|miz}));;

let LEAP_YEAR_2400 = Miz3_inline.prove
 (`leap_year 2400`,
  ("@binding:Examples/doomsday.ml:82:4:LEAP_YEAR_2400:0", {miz|(leap_year:num->bool) 2400 [1]
proof
  2400 MOD 4 = 0 /\ ~(2400 MOD 100 = 0) \/ 2400 MOD 400 = 0 [2]
    by CONV_TAC NUM_REDUCE_CONV;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEAP_YEAR_MOD]),2;
|miz}));;

(* Useful tactic for 12-month case splits *)
let MONTH_CASES_TAC =
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ_ALT; ARITH_RULE `n <= 12 <=> n < 13`] THEN
  CONV_TAC EXPAND_CASES_CONV;;

(* Days in month bounds *)
let DAYS_IN_MONTH_POS = Miz3_inline.prove
 (`!y m. 1 <= m /\ m <= 12 ==> 1 <= days_in_month y m`,
  ("@binding:Examples/doomsday.ml:92:4:DAYS_IN_MONTH_POS:0", {miz|!(y:num) (m:num).
    1 <= (m:num) /\ (m:num) <= 12
    ==> 1 <= (days_in_month:num->num->num) (y:num) (m:num) [1]
proof
  !(y:num).
      (1 <= 0 ==> 1 <= (days_in_month:num->num->num) (y:num) 0) /\
      (1 <= 1 ==> 1 <= (days_in_month:num->num->num) (y:num) 1) /\
      (1 <= 2 ==> 1 <= (days_in_month:num->num->num) (y:num) 2) /\
      (1 <= 3 ==> 1 <= (days_in_month:num->num->num) (y:num) 3) /\
      (1 <= 4 ==> 1 <= (days_in_month:num->num->num) (y:num) 4) /\
      (1 <= 5 ==> 1 <= (days_in_month:num->num->num) (y:num) 5) /\
      (1 <= 6 ==> 1 <= (days_in_month:num->num->num) (y:num) 6) /\
      (1 <= 7 ==> 1 <= (days_in_month:num->num->num) (y:num) 7) /\
      (1 <= 8 ==> 1 <= (days_in_month:num->num->num) (y:num) 8) /\
      (1 <= 9 ==> 1 <= (days_in_month:num->num->num) (y:num) 9) /\
      (1 <= 10 ==> 1 <= (days_in_month:num->num->num) (y:num) 10) /\
      (1 <= 11 ==> 1 <= (days_in_month:num->num->num) (y:num) 11) /\
      (1 <= 12 ==> 1 <= (days_in_month:num->num->num) (y:num) 12) [2]
  proof
    let y be num;
    (1 <= 0
    ==> 1 <=
     (if 0 = 1 then 31
      else if 0 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 0 = 3 then 31
      else if 0 = 4 then 30
      else if 0 = 5 then 31
      else if 0 = 6 then 30
      else if 0 = 7 then 31
      else if 0 = 8 then 31
      else if 0 = 9 then 30
      else if 0 = 10 then 31
      else if 0 = 11 then 30
      else if 0 = 12 then 31
      else 0)) /\
    (1 <= 1 ==> 1 <= 31) /\
    (1 <= 2
    ==> 1 <=
     (if 2 = 1
      then 31
      else if (leap_year:num->bool) (y:num) then 29 else 28)) /\
    (1 <= 3
    ==> 1 <=
     (if 3 = 1
      then 31
      else if 3 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else 31)) /\
    (1 <= 4
    ==> 1 <=
     (if 4 = 1
      then 31
      else if 4 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else if 4 = 3 then 31 else 30)) /\
    (1 <= 5
    ==> 1 <=
     (if 5 = 1
      then 31
      else if 5 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else if 5 = 3 then 31 else if 5 = 4 then 30 else 31)) /\
    (1 <= 6
    ==> 1 <=
     (if 6 = 1 then 31
      else if 6 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 6 = 3 then 31
      else if 6 = 4 then 30
      else if 6 = 5 then 31
      else 30)) /\
    (1 <= 7
    ==> 1 <=
     (if 7 = 1 then 31
      else if 7 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 7 = 3 then 31
      else if 7 = 4 then 30
      else if 7 = 5 then 31
      else if 7 = 6 then 30
      else 31)) /\
    (1 <= 8
    ==> 1 <=
     (if 8 = 1 then 31
      else if 8 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 8 = 3 then 31
      else if 8 = 4 then 30
      else if 8 = 5 then 31
      else if 8 = 6 then 30
      else if 8 = 7 then 31
      else 31)) /\
    (1 <= 9
    ==> 1 <=
     (if 9 = 1 then 31
      else if 9 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 9 = 3 then 31
      else if 9 = 4 then 30
      else if 9 = 5 then 31
      else if 9 = 6 then 30
      else if 9 = 7 then 31
      else if 9 = 8 then 31
      else 30)) /\
    (1 <= 10
    ==> 1 <=
     (if 10 = 1 then 31
      else if 10 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 10 = 3 then 31
      else if 10 = 4 then 30
      else if 10 = 5 then 31
      else if 10 = 6 then 30
      else if 10 = 7 then 31
      else if 10 = 8 then 31
      else if 10 = 9 then 30
      else 31)) /\
    (1 <= 11
    ==> 1 <=
     (if 11 = 1 then 31
      else if 11 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 11 = 3 then 31
      else if 11 = 4 then 30
      else if 11 = 5 then 31
      else if 11 = 6 then 30
      else if 11 = 7 then 31
      else if 11 = 8 then 31
      else if 11 = 9 then 30
      else if 11 = 10 then 31
      else 30)) /\
    (1 <= 12
    ==> 1 <=
     (if 12 = 1 then 31
      else if 12 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 12 = 3 then 31
      else if 12 = 4 then 30
      else if 12 = 5 then 31
      else if 12 = 6 then 30
      else if 12 = 7 then 31
      else if 12 = 8 then 31
      else if 12 = 9 then 30
      else if 12 = 10 then 31
      else if 12 = 11 then 30
      else 31)) [3] by ARITH_TAC;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [days_in_month]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MONTH_CASES_TAC),2;
|miz}));;

let DAYS_IN_MONTH_UPPER = Miz3_inline.prove
 (`!y m. days_in_month y m <= 31`,
  ("@binding:Examples/doomsday.ml:97:4:DAYS_IN_MONTH_UPPER:0", {miz|!(y:num) (m:num). (days_in_month:num->num->num) (y:num) (m:num) <= 31 [1]
proof
  let y m be num;
  (m:num) = 1 ==> 31 <= 31 [2]
  proof
    assume (m:num) = 1 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),3;
  (leap_year:num->bool) (y:num)
  ==> (m:num) = 2
  ==> ~((m:num) = 1)
  ==> 29 <= 31 [4]
  proof
    assume (leap_year:num->bool) (y:num) [5];
    assume (m:num) = 2 [6];
    assume ~((m:num) = 1) [7];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),7,6,5;
  ~(leap_year:num->bool) (y:num)
  ==> (m:num) = 2
  ==> ~((m:num) = 1)
  ==> 28 <= 31 [8]
  proof
    assume ~(leap_year:num->bool) (y:num) [9];
    assume (m:num) = 2 [10];
    assume ~((m:num) = 1) [11];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),11,10,9;
  (m:num) = 3 ==> ~((m:num) = 2) ==> ~((m:num) = 1) ==> 31 <= 31 [12]
  proof
    assume (m:num) = 3 [13];
    assume ~((m:num) = 2) [14];
    assume ~((m:num) = 1) [15];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),15,14,13;
  (m:num) = 4
  ==> ~((m:num) = 3)
  ==> ~((m:num) = 2)
  ==> ~((m:num) = 1)
  ==> 30 <= 31 [16]
  proof
    assume (m:num) = 4 [17];
    assume ~((m:num) = 3) [18];
    assume ~((m:num) = 2) [19];
    assume ~((m:num) = 1) [20];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),20,19,18,17;
  (m:num) = 5
  ==> ~((m:num) = 4)
  ==> ~((m:num) = 3)
  ==> ~((m:num) = 2)
  ==> ~((m:num) = 1)
  ==> 31 <= 31 [21]
  proof
    assume (m:num) = 5 [22];
    assume ~((m:num) = 4) [23];
    assume ~((m:num) = 3) [24];
    assume ~((m:num) = 2) [25];
    assume ~((m:num) = 1) [26];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),26,25,24,23,22;
  (m:num) = 6
  ==> ~((m:num) = 5)
  ==> ~((m:num) = 4)
  ==> ~((m:num) = 3)
  ==> ~((m:num) = 2)
  ==> ~((m:num) = 1)
  ==> 30 <= 31 [27]
  proof
    assume (m:num) = 6 [28];
    assume ~((m:num) = 5) [29];
    assume ~((m:num) = 4) [30];
    assume ~((m:num) = 3) [31];
    assume ~((m:num) = 2) [32];
    assume ~((m:num) = 1) [33];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ARITH_TAC),33,32,31,30,29,28;
  (m:num) = 7
  ==> ~((m:num) = 6)
  ==> ~((m:num) = 5)
  ==> ~((m:num) = 4)
  ==> ~((m:num) = 3)
  ==> ~((m:num) = 2)
  ==> ~((m:num) = 1)
  ==> 31 <= 31 [34]
  proof
    assume (m:num) = 7 [35];
    assume ~((m:num) = 6) [36];
    assume ~((m:num) = 5) [37];
    assume ~((m:num) = 4) [38];
    assume ~((m:num) = 3) [39];
    assume ~((m:num) = 2) [40];
    assume ~((m:num) = 1) [41];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),41,40,39,38,37,36,35;
  (m:num) = 8
  ==> ~((m:num) = 7)
  ==> ~((m:num) = 6)
  ==> ~((m:num) = 5)
  ==> ~((m:num) = 4)
  ==> ~((m:num) = 3)
  ==> ~((m:num) = 2)
  ==> ~((m:num) = 1)
  ==> 31 <= 31 [42]
  proof
    assume (m:num) = 8 [43];
    assume ~((m:num) = 7) [44];
    assume ~((m:num) = 6) [45];
    assume ~((m:num) = 5) [46];
    assume ~((m:num) = 4) [47];
    assume ~((m:num) = 3) [48];
    assume ~((m:num) = 2) [49];
    assume ~((m:num) = 1) [50];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),50,49,48,47,46,45,44,43;
  (m:num) = 9
  ==> ~((m:num) = 8)
  ==> ~((m:num) = 7)
  ==> ~((m:num) = 6)
  ==> ~((m:num) = 5)
  ==> ~((m:num) = 4)
  ==> ~((m:num) = 3)
  ==> ~((m:num) = 2)
  ==> ~((m:num) = 1)
  ==> 30 <= 31 [51]
  proof
    assume (m:num) = 9 [52];
    assume ~((m:num) = 8) [53];
    assume ~((m:num) = 7) [54];
    assume ~((m:num) = 6) [55];
    assume ~((m:num) = 5) [56];
    assume ~((m:num) = 4) [57];
    assume ~((m:num) = 3) [58];
    assume ~((m:num) = 2) [59];
    assume ~((m:num) = 1) [60];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),60,59,58,57,56,55,54,53,52;
  (m:num) = 10
  ==> ~((m:num) = 9)
  ==> ~((m:num) = 8)
  ==> ~((m:num) = 7)
  ==> ~((m:num) = 6)
  ==> ~((m:num) = 5)
  ==> ~((m:num) = 4)
  ==> ~((m:num) = 3)
  ==> ~((m:num) = 2)
  ==> ~((m:num) = 1)
  ==> 31 <= 31 [61]
  proof
    assume (m:num) = 10 [62];
    assume ~((m:num) = 9) [63];
    assume ~((m:num) = 8) [64];
    assume ~((m:num) = 7) [65];
    assume ~((m:num) = 6) [66];
    assume ~((m:num) = 5) [67];
    assume ~((m:num) = 4) [68];
    assume ~((m:num) = 3) [69];
    assume ~((m:num) = 2) [70];
    assume ~((m:num) = 1) [71];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),71,70,69,68,67,66,65,64,63,62;
  (m:num) = 11
  ==> ~((m:num) = 10)
  ==> ~((m:num) = 9)
  ==> ~((m:num) = 8)
  ==> ~((m:num) = 7)
  ==> ~((m:num) = 6)
  ==> ~((m:num) = 5)
  ==> ~((m:num) = 4)
  ==> ~((m:num) = 3)
  ==> ~((m:num) = 2)
  ==> ~((m:num) = 1)
  ==> 30 <= 31 [72]
  proof
    assume (m:num) = 11 [73];
    assume ~((m:num) = 10) [74];
    assume ~((m:num) = 9) [75];
    assume ~((m:num) = 8) [76];
    assume ~((m:num) = 7) [77];
    assume ~((m:num) = 6) [78];
    assume ~((m:num) = 5) [79];
    assume ~((m:num) = 4) [80];
    assume ~((m:num) = 3) [81];
    assume ~((m:num) = 2) [82];
    assume ~((m:num) = 1) [83];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),83,82,81,80,79,78,77,76,75,74,73;
  (m:num) = 12
  ==> ~((m:num) = 11)
  ==> ~((m:num) = 10)
  ==> ~((m:num) = 9)
  ==> ~((m:num) = 8)
  ==> ~((m:num) = 7)
  ==> ~((m:num) = 6)
  ==> ~((m:num) = 5)
  ==> ~((m:num) = 4)
  ==> ~((m:num) = 3)
  ==> ~((m:num) = 2)
  ==> ~((m:num) = 1)
  ==> 31 <= 31 [84]
  proof
    assume (m:num) = 12 [85];
    assume ~((m:num) = 11) [86];
    assume ~((m:num) = 10) [87];
    assume ~((m:num) = 9) [88];
    assume ~((m:num) = 8) [89];
    assume ~((m:num) = 7) [90];
    assume ~((m:num) = 6) [91];
    assume ~((m:num) = 5) [92];
    assume ~((m:num) = 4) [93];
    assume ~((m:num) = 3) [94];
    assume ~((m:num) = 2) [95];
    assume ~((m:num) = 1) [96];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),96,95,94,93,92,91,90,89,88,87,86,85;
  ~((m:num) = 12)
  ==> ~((m:num) = 11)
  ==> ~((m:num) = 10)
  ==> ~((m:num) = 9)
  ==> ~((m:num) = 8)
  ==> ~((m:num) = 7)
  ==> ~((m:num) = 6)
  ==> ~((m:num) = 5)
  ==> ~((m:num) = 4)
  ==> ~((m:num) = 3)
  ==> ~((m:num) = 2)
  ==> ~((m:num) = 1)
  ==> 0 <= 31 [97]
  proof
    assume ~((m:num) = 12) [98];
    assume ~((m:num) = 11) [99];
    assume ~((m:num) = 10) [100];
    assume ~((m:num) = 9) [101];
    assume ~((m:num) = 8) [102];
    assume ~((m:num) = 7) [103];
    assume ~((m:num) = 6) [104];
    assume ~((m:num) = 5) [105];
    assume ~((m:num) = 4) [106];
    assume ~((m:num) = 3) [107];
    assume ~((m:num) = 2) [108];
    assume ~((m:num) = 1) [109];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),109,108,107,106,105,104,103,102,101,100,99,98;
  (if (m:num) = 1 then 31
   else if (m:num) = 2 then if (leap_year:num->bool) (y:num)
                            then 29
                            else 28
   else if (m:num) = 3 then 31
   else if (m:num) = 4 then 30
   else if (m:num) = 5 then 31
   else if (m:num) = 6 then 30
   else if (m:num) = 7 then 31
   else if (m:num) = 8 then 31
   else if (m:num) = 9 then 30
   else if (m:num) = 10 then 31
   else if (m:num) = 11 then 30
   else if (m:num) = 12 then 31
   else 0) <=
  31 [110]
    by MIZ3_HOL_BRANCHES [] 14 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),2,4,8,12,16,21,27,34,42,51,61,72,84,97;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [days_in_month]),110;
|miz}));;

(* ========================================================================= *)
(* Part 2: Day counting                                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Cumulative days before a given month within a year                        *)
(* ------------------------------------------------------------------------- *)

let cumdays_before = new_definition
 `cumdays_before y m =
    if m <= 1 then 0
    else if m = 2 then 31
    else if m = 3 then (if leap_year y then 60 else 59)
    else if m = 4 then (if leap_year y then 91 else 90)
    else if m = 5 then (if leap_year y then 121 else 120)
    else if m = 6 then (if leap_year y then 152 else 151)
    else if m = 7 then (if leap_year y then 182 else 181)
    else if m = 8 then (if leap_year y then 213 else 212)
    else if m = 9 then (if leap_year y then 244 else 243)
    else if m = 10 then (if leap_year y then 274 else 273)
    else if m = 11 then (if leap_year y then 305 else 304)
    else if m = 12 then (if leap_year y then 335 else 334)
    else (if leap_year y then 366 else 365)`;;

(* ------------------------------------------------------------------------- *)
(* Day of year: ordinal day number within a year (January 1 = 1)             *)
(* ------------------------------------------------------------------------- *)

let day_of_year = new_definition
 `day_of_year y m d = cumdays_before y m + d`;;

(* Cumdays_before is consistent with days_in_month: each step adds one       *)
let CUMDAYS_BEFORE_STEP = Miz3_inline.prove
 (`!y m. 1 <= m /\ m <= 12 ==>
         cumdays_before y (m + 1) = cumdays_before y m + days_in_month y m`,
  ("@binding:Examples/doomsday.ml:134:4:CUMDAYS_BEFORE_STEP:0", {miz|!(y:num) (m:num).
    1 <= (m:num) /\ (m:num) <= 12
    ==> (cumdays_before:num->num->num) (y:num) ((m:num) + 1) =
        (cumdays_before:num->num->num) (y:num) (m:num) +
        (days_in_month:num->num->num) (y:num) (m:num) [1]
proof
  !(y:num).
      (1 <= 0
       ==> (cumdays_before:num->num->num) (y:num) (0 + 1) =
           (cumdays_before:num->num->num) (y:num) 0 +
           (days_in_month:num->num->num) (y:num) 0) /\
      (1 <= 1
       ==> (cumdays_before:num->num->num) (y:num) (1 + 1) =
           (cumdays_before:num->num->num) (y:num) 1 +
           (days_in_month:num->num->num) (y:num) 1) /\
      (1 <= 2
       ==> (cumdays_before:num->num->num) (y:num) (2 + 1) =
           (cumdays_before:num->num->num) (y:num) 2 +
           (days_in_month:num->num->num) (y:num) 2) /\
      (1 <= 3
       ==> (cumdays_before:num->num->num) (y:num) (3 + 1) =
           (cumdays_before:num->num->num) (y:num) 3 +
           (days_in_month:num->num->num) (y:num) 3) /\
      (1 <= 4
       ==> (cumdays_before:num->num->num) (y:num) (4 + 1) =
           (cumdays_before:num->num->num) (y:num) 4 +
           (days_in_month:num->num->num) (y:num) 4) /\
      (1 <= 5
       ==> (cumdays_before:num->num->num) (y:num) (5 + 1) =
           (cumdays_before:num->num->num) (y:num) 5 +
           (days_in_month:num->num->num) (y:num) 5) /\
      (1 <= 6
       ==> (cumdays_before:num->num->num) (y:num) (6 + 1) =
           (cumdays_before:num->num->num) (y:num) 6 +
           (days_in_month:num->num->num) (y:num) 6) /\
      (1 <= 7
       ==> (cumdays_before:num->num->num) (y:num) (7 + 1) =
           (cumdays_before:num->num->num) (y:num) 7 +
           (days_in_month:num->num->num) (y:num) 7) /\
      (1 <= 8
       ==> (cumdays_before:num->num->num) (y:num) (8 + 1) =
           (cumdays_before:num->num->num) (y:num) 8 +
           (days_in_month:num->num->num) (y:num) 8) /\
      (1 <= 9
       ==> (cumdays_before:num->num->num) (y:num) (9 + 1) =
           (cumdays_before:num->num->num) (y:num) 9 +
           (days_in_month:num->num->num) (y:num) 9) /\
      (1 <= 10
       ==> (cumdays_before:num->num->num) (y:num) (10 + 1) =
           (cumdays_before:num->num->num) (y:num) 10 +
           (days_in_month:num->num->num) (y:num) 10) /\
      (1 <= 11
       ==> (cumdays_before:num->num->num) (y:num) (11 + 1) =
           (cumdays_before:num->num->num) (y:num) 11 +
           (days_in_month:num->num->num) (y:num) 11) /\
      (1 <= 12
       ==> (cumdays_before:num->num->num) (y:num) (12 + 1) =
           (cumdays_before:num->num->num) (y:num) 12 +
           (days_in_month:num->num->num) (y:num) 12) [2]
  proof
    let y be num;
    (1 <= 0
    ==> (if 0 + 1 <= 1 then 0
      else if 0 + 1 = 2 then 31
      else if 0 + 1 = 3 then if (leap_year:num->bool) (y:num)
                             then 60
                             else 59
      else if 0 + 1 = 4 then if (leap_year:num->bool) (y:num)
                             then 91
                             else 90
      else if 0 + 1 = 5 then if (leap_year:num->bool) (y:num)
                             then 121
                             else 120
      else if 0 + 1 = 6 then if (leap_year:num->bool) (y:num)
                             then 152
                             else 151
      else if 0 + 1 = 7 then if (leap_year:num->bool) (y:num)
                             then 182
                             else 181
      else if 0 + 1 = 8 then if (leap_year:num->bool) (y:num)
                             then 213
                             else 212
      else if 0 + 1 = 9 then if (leap_year:num->bool) (y:num)
                             then 244
                             else 243
      else if 0 + 1 = 10 then if (leap_year:num->bool) (y:num)
                              then 274
                              else 273
      else if 0 + 1 = 11 then if (leap_year:num->bool) (y:num)
                              then 305
                              else 304
      else if 0 + 1 = 12 then if (leap_year:num->bool) (y:num)
                              then 335
                              else 334
      else if (leap_year:num->bool) (y:num) then 366
      else 365) =
     (if 0 <= 1 then 0
      else if 0 = 2 then 31
      else if 0 = 3 then if (leap_year:num->bool) (y:num)
                         then 60
                         else 59
      else if 0 = 4 then if (leap_year:num->bool) (y:num)
                         then 91
                         else 90
      else if 0 = 5 then if (leap_year:num->bool) (y:num)
                         then 121
                         else 120
      else if 0 = 6 then if (leap_year:num->bool) (y:num)
                         then 152
                         else 151
      else if 0 = 7 then if (leap_year:num->bool) (y:num)
                         then 182
                         else 181
      else if 0 = 8 then if (leap_year:num->bool) (y:num)
                         then 213
                         else 212
      else if 0 = 9 then if (leap_year:num->bool) (y:num)
                         then 244
                         else 243
      else if 0 = 10 then if (leap_year:num->bool) (y:num)
                          then 274
                          else 273
      else if 0 = 11 then if (leap_year:num->bool) (y:num)
                          then 305
                          else 304
      else if 0 = 12 then if (leap_year:num->bool) (y:num)
                          then 335
                          else 334
      else if (leap_year:num->bool) (y:num) then 366
      else 365) +
     (if 0 = 1 then 31
      else if 0 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 0 = 3 then 31
      else if 0 = 4 then 30
      else if 0 = 5 then 31
      else if 0 = 6 then 30
      else if 0 = 7 then 31
      else if 0 = 8 then 31
      else if 0 = 9 then 30
      else if 0 = 10 then 31
      else if 0 = 11 then 30
      else if 0 = 12 then 31
      else 0)) /\
    (1 <= 1
    ==> (if 1 + 1 <= 1 then 0
      else if 1 + 1 = 2 then 31
      else if 1 + 1 = 3 then if (leap_year:num->bool) (y:num)
                             then 60
                             else 59
      else if 1 + 1 = 4 then if (leap_year:num->bool) (y:num)
                             then 91
                             else 90
      else if 1 + 1 = 5 then if (leap_year:num->bool) (y:num)
                             then 121
                             else 120
      else if 1 + 1 = 6 then if (leap_year:num->bool) (y:num)
                             then 152
                             else 151
      else if 1 + 1 = 7 then if (leap_year:num->bool) (y:num)
                             then 182
                             else 181
      else if 1 + 1 = 8 then if (leap_year:num->bool) (y:num)
                             then 213
                             else 212
      else if 1 + 1 = 9 then if (leap_year:num->bool) (y:num)
                             then 244
                             else 243
      else if 1 + 1 = 10 then if (leap_year:num->bool) (y:num)
                              then 274
                              else 273
      else if 1 + 1 = 11 then if (leap_year:num->bool) (y:num)
                              then 305
                              else 304
      else if 1 + 1 = 12 then if (leap_year:num->bool) (y:num)
                              then 335
                              else 334
      else if (leap_year:num->bool) (y:num) then 366
      else 365) =
     (if 1 <= 1 then 0
      else if 1 = 2 then 31
      else if 1 = 3 then if (leap_year:num->bool) (y:num)
                         then 60
                         else 59
      else if 1 = 4 then if (leap_year:num->bool) (y:num)
                         then 91
                         else 90
      else if 1 = 5 then if (leap_year:num->bool) (y:num)
                         then 121
                         else 120
      else if 1 = 6 then if (leap_year:num->bool) (y:num)
                         then 152
                         else 151
      else if 1 = 7 then if (leap_year:num->bool) (y:num)
                         then 182
                         else 181
      else if 1 = 8 then if (leap_year:num->bool) (y:num)
                         then 213
                         else 212
      else if 1 = 9 then if (leap_year:num->bool) (y:num)
                         then 244
                         else 243
      else if 1 = 10 then if (leap_year:num->bool) (y:num)
                          then 274
                          else 273
      else if 1 = 11 then if (leap_year:num->bool) (y:num)
                          then 305
                          else 304
      else if 1 = 12 then if (leap_year:num->bool) (y:num)
                          then 335
                          else 334
      else if (leap_year:num->bool) (y:num) then 366
      else 365) +
     31) /\
    (1 <= 2
    ==> (if 2 + 1 <= 1 then 0
      else if 2 + 1 = 2 then 31
      else if 2 + 1 = 3 then if (leap_year:num->bool) (y:num)
                             then 60
                             else 59
      else if 2 + 1 = 4 then if (leap_year:num->bool) (y:num)
                             then 91
                             else 90
      else if 2 + 1 = 5 then if (leap_year:num->bool) (y:num)
                             then 121
                             else 120
      else if 2 + 1 = 6 then if (leap_year:num->bool) (y:num)
                             then 152
                             else 151
      else if 2 + 1 = 7 then if (leap_year:num->bool) (y:num)
                             then 182
                             else 181
      else if 2 + 1 = 8 then if (leap_year:num->bool) (y:num)
                             then 213
                             else 212
      else if 2 + 1 = 9 then if (leap_year:num->bool) (y:num)
                             then 244
                             else 243
      else if 2 + 1 = 10 then if (leap_year:num->bool) (y:num)
                              then 274
                              else 273
      else if 2 + 1 = 11 then if (leap_year:num->bool) (y:num)
                              then 305
                              else 304
      else if 2 + 1 = 12 then if (leap_year:num->bool) (y:num)
                              then 335
                              else 334
      else if (leap_year:num->bool) (y:num) then 366
      else 365) =
     (if 2 <= 1 then 0 else 31) +
     (if 2 = 1
      then 31
      else if (leap_year:num->bool) (y:num) then 29 else 28)) /\
    (1 <= 3
    ==> (if 3 + 1 <= 1 then 0
      else if 3 + 1 = 2 then 31
      else if 3 + 1 = 3 then if (leap_year:num->bool) (y:num)
                             then 60
                             else 59
      else if 3 + 1 = 4 then if (leap_year:num->bool) (y:num)
                             then 91
                             else 90
      else if 3 + 1 = 5 then if (leap_year:num->bool) (y:num)
                             then 121
                             else 120
      else if 3 + 1 = 6 then if (leap_year:num->bool) (y:num)
                             then 152
                             else 151
      else if 3 + 1 = 7 then if (leap_year:num->bool) (y:num)
                             then 182
                             else 181
      else if 3 + 1 = 8 then if (leap_year:num->bool) (y:num)
                             then 213
                             else 212
      else if 3 + 1 = 9 then if (leap_year:num->bool) (y:num)
                             then 244
                             else 243
      else if 3 + 1 = 10 then if (leap_year:num->bool) (y:num)
                              then 274
                              else 273
      else if 3 + 1 = 11 then if (leap_year:num->bool) (y:num)
                              then 305
                              else 304
      else if 3 + 1 = 12 then if (leap_year:num->bool) (y:num)
                              then 335
                              else 334
      else if (leap_year:num->bool) (y:num) then 366
      else 365) =
     (if 3 <= 1
      then 0
      else if 3 = 2
           then 31
           else if (leap_year:num->bool) (y:num) then 60 else 59) +
     (if 3 = 1
      then 31
      else if 3 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else 31)) /\
    (1 <= 4
    ==> (if 4 + 1 <= 1 then 0
      else if 4 + 1 = 2 then 31
      else if 4 + 1 = 3 then if (leap_year:num->bool) (y:num)
                             then 60
                             else 59
      else if 4 + 1 = 4 then if (leap_year:num->bool) (y:num)
                             then 91
                             else 90
      else if 4 + 1 = 5 then if (leap_year:num->bool) (y:num)
                             then 121
                             else 120
      else if 4 + 1 = 6 then if (leap_year:num->bool) (y:num)
                             then 152
                             else 151
      else if 4 + 1 = 7 then if (leap_year:num->bool) (y:num)
                             then 182
                             else 181
      else if 4 + 1 = 8 then if (leap_year:num->bool) (y:num)
                             then 213
                             else 212
      else if 4 + 1 = 9 then if (leap_year:num->bool) (y:num)
                             then 244
                             else 243
      else if 4 + 1 = 10 then if (leap_year:num->bool) (y:num)
                              then 274
                              else 273
      else if 4 + 1 = 11 then if (leap_year:num->bool) (y:num)
                              then 305
                              else 304
      else if 4 + 1 = 12 then if (leap_year:num->bool) (y:num)
                              then 335
                              else 334
      else if (leap_year:num->bool) (y:num) then 366
      else 365) =
     (if 4 <= 1
      then 0
      else if 4 = 2
           then 31
           else if 4 = 3
                then if (leap_year:num->bool) (y:num) then 60 else 59
                else if (leap_year:num->bool) (y:num) then 91 else 90) +
     (if 4 = 1
      then 31
      else if 4 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else if 4 = 3 then 31 else 30)) /\
    (1 <= 5
    ==> (if 5 + 1 <= 1 then 0
      else if 5 + 1 = 2 then 31
      else if 5 + 1 = 3 then if (leap_year:num->bool) (y:num)
                             then 60
                             else 59
      else if 5 + 1 = 4 then if (leap_year:num->bool) (y:num)
                             then 91
                             else 90
      else if 5 + 1 = 5 then if (leap_year:num->bool) (y:num)
                             then 121
                             else 120
      else if 5 + 1 = 6 then if (leap_year:num->bool) (y:num)
                             then 152
                             else 151
      else if 5 + 1 = 7 then if (leap_year:num->bool) (y:num)
                             then 182
                             else 181
      else if 5 + 1 = 8 then if (leap_year:num->bool) (y:num)
                             then 213
                             else 212
      else if 5 + 1 = 9 then if (leap_year:num->bool) (y:num)
                             then 244
                             else 243
      else if 5 + 1 = 10 then if (leap_year:num->bool) (y:num)
                              then 274
                              else 273
      else if 5 + 1 = 11 then if (leap_year:num->bool) (y:num)
                              then 305
                              else 304
      else if 5 + 1 = 12 then if (leap_year:num->bool) (y:num)
                              then 335
                              else 334
      else if (leap_year:num->bool) (y:num) then 366
      else 365) =
     (if 5 <= 1 then 0
      else if 5 = 2 then 31
      else if 5 = 3 then if (leap_year:num->bool) (y:num)
                         then 60
                         else 59
      else if 5 = 4 then if (leap_year:num->bool) (y:num)
                         then 91
                         else 90
      else if (leap_year:num->bool) (y:num) then 121
      else 120) +
     (if 5 = 1
      then 31
      else if 5 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else if 5 = 3 then 31 else if 5 = 4 then 30 else 31)) /\
    (1 <= 6
    ==> (if 6 + 1 <= 1 then 0
      else if 6 + 1 = 2 then 31
      else if 6 + 1 = 3 then if (leap_year:num->bool) (y:num)
                             then 60
                             else 59
      else if 6 + 1 = 4 then if (leap_year:num->bool) (y:num)
                             then 91
                             else 90
      else if 6 + 1 = 5 then if (leap_year:num->bool) (y:num)
                             then 121
                             else 120
      else if 6 + 1 = 6 then if (leap_year:num->bool) (y:num)
                             then 152
                             else 151
      else if 6 + 1 = 7 then if (leap_year:num->bool) (y:num)
                             then 182
                             else 181
      else if 6 + 1 = 8 then if (leap_year:num->bool) (y:num)
                             then 213
                             else 212
      else if 6 + 1 = 9 then if (leap_year:num->bool) (y:num)
                             then 244
                             else 243
      else if 6 + 1 = 10 then if (leap_year:num->bool) (y:num)
                              then 274
                              else 273
      else if 6 + 1 = 11 then if (leap_year:num->bool) (y:num)
                              then 305
                              else 304
      else if 6 + 1 = 12 then if (leap_year:num->bool) (y:num)
                              then 335
                              else 334
      else if (leap_year:num->bool) (y:num) then 366
      else 365) =
     (if 6 <= 1 then 0
      else if 6 = 2 then 31
      else if 6 = 3 then if (leap_year:num->bool) (y:num)
                         then 60
                         else 59
      else if 6 = 4 then if (leap_year:num->bool) (y:num)
                         then 91
                         else 90
      else if 6 = 5 then if (leap_year:num->bool) (y:num)
                         then 121
                         else 120
      else if (leap_year:num->bool) (y:num) then 152
      else 151) +
     (if 6 = 1 then 31
      else if 6 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 6 = 3 then 31
      else if 6 = 4 then 30
      else if 6 = 5 then 31
      else 30)) /\
    (1 <= 7
    ==> (if 7 + 1 <= 1 then 0
      else if 7 + 1 = 2 then 31
      else if 7 + 1 = 3 then if (leap_year:num->bool) (y:num)
                             then 60
                             else 59
      else if 7 + 1 = 4 then if (leap_year:num->bool) (y:num)
                             then 91
                             else 90
      else if 7 + 1 = 5 then if (leap_year:num->bool) (y:num)
                             then 121
                             else 120
      else if 7 + 1 = 6 then if (leap_year:num->bool) (y:num)
                             then 152
                             else 151
      else if 7 + 1 = 7 then if (leap_year:num->bool) (y:num)
                             then 182
                             else 181
      else if 7 + 1 = 8 then if (leap_year:num->bool) (y:num)
                             then 213
                             else 212
      else if 7 + 1 = 9 then if (leap_year:num->bool) (y:num)
                             then 244
                             else 243
      else if 7 + 1 = 10 then if (leap_year:num->bool) (y:num)
                              then 274
                              else 273
      else if 7 + 1 = 11 then if (leap_year:num->bool) (y:num)
                              then 305
                              else 304
      else if 7 + 1 = 12 then if (leap_year:num->bool) (y:num)
                              then 335
                              else 334
      else if (leap_year:num->bool) (y:num) then 366
      else 365) =
     (if 7 <= 1 then 0
      else if 7 = 2 then 31
      else if 7 = 3 then if (leap_year:num->bool) (y:num)
                         then 60
                         else 59
      else if 7 = 4 then if (leap_year:num->bool) (y:num)
                         then 91
                         else 90
      else if 7 = 5 then if (leap_year:num->bool) (y:num)
                         then 121
                         else 120
      else if 7 = 6 then if (leap_year:num->bool) (y:num)
                         then 152
                         else 151
      else if (leap_year:num->bool) (y:num) then 182
      else 181) +
     (if 7 = 1 then 31
      else if 7 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 7 = 3 then 31
      else if 7 = 4 then 30
      else if 7 = 5 then 31
      else if 7 = 6 then 30
      else 31)) /\
    (1 <= 8
    ==> (if 8 + 1 <= 1 then 0
      else if 8 + 1 = 2 then 31
      else if 8 + 1 = 3 then if (leap_year:num->bool) (y:num)
                             then 60
                             else 59
      else if 8 + 1 = 4 then if (leap_year:num->bool) (y:num)
                             then 91
                             else 90
      else if 8 + 1 = 5 then if (leap_year:num->bool) (y:num)
                             then 121
                             else 120
      else if 8 + 1 = 6 then if (leap_year:num->bool) (y:num)
                             then 152
                             else 151
      else if 8 + 1 = 7 then if (leap_year:num->bool) (y:num)
                             then 182
                             else 181
      else if 8 + 1 = 8 then if (leap_year:num->bool) (y:num)
                             then 213
                             else 212
      else if 8 + 1 = 9 then if (leap_year:num->bool) (y:num)
                             then 244
                             else 243
      else if 8 + 1 = 10 then if (leap_year:num->bool) (y:num)
                              then 274
                              else 273
      else if 8 + 1 = 11 then if (leap_year:num->bool) (y:num)
                              then 305
                              else 304
      else if 8 + 1 = 12 then if (leap_year:num->bool) (y:num)
                              then 335
                              else 334
      else if (leap_year:num->bool) (y:num) then 366
      else 365) =
     (if 8 <= 1 then 0
      else if 8 = 2 then 31
      else if 8 = 3 then if (leap_year:num->bool) (y:num)
                         then 60
                         else 59
      else if 8 = 4 then if (leap_year:num->bool) (y:num)
                         then 91
                         else 90
      else if 8 = 5 then if (leap_year:num->bool) (y:num)
                         then 121
                         else 120
      else if 8 = 6 then if (leap_year:num->bool) (y:num)
                         then 152
                         else 151
      else if 8 = 7 then if (leap_year:num->bool) (y:num)
                         then 182
                         else 181
      else if (leap_year:num->bool) (y:num) then 213
      else 212) +
     (if 8 = 1 then 31
      else if 8 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 8 = 3 then 31
      else if 8 = 4 then 30
      else if 8 = 5 then 31
      else if 8 = 6 then 30
      else if 8 = 7 then 31
      else 31)) /\
    (1 <= 9
    ==> (if 9 + 1 <= 1 then 0
      else if 9 + 1 = 2 then 31
      else if 9 + 1 = 3 then if (leap_year:num->bool) (y:num)
                             then 60
                             else 59
      else if 9 + 1 = 4 then if (leap_year:num->bool) (y:num)
                             then 91
                             else 90
      else if 9 + 1 = 5 then if (leap_year:num->bool) (y:num)
                             then 121
                             else 120
      else if 9 + 1 = 6 then if (leap_year:num->bool) (y:num)
                             then 152
                             else 151
      else if 9 + 1 = 7 then if (leap_year:num->bool) (y:num)
                             then 182
                             else 181
      else if 9 + 1 = 8 then if (leap_year:num->bool) (y:num)
                             then 213
                             else 212
      else if 9 + 1 = 9 then if (leap_year:num->bool) (y:num)
                             then 244
                             else 243
      else if 9 + 1 = 10 then if (leap_year:num->bool) (y:num)
                              then 274
                              else 273
      else if 9 + 1 = 11 then if (leap_year:num->bool) (y:num)
                              then 305
                              else 304
      else if 9 + 1 = 12 then if (leap_year:num->bool) (y:num)
                              then 335
                              else 334
      else if (leap_year:num->bool) (y:num) then 366
      else 365) =
     (if 9 <= 1 then 0
      else if 9 = 2 then 31
      else if 9 = 3 then if (leap_year:num->bool) (y:num)
                         then 60
                         else 59
      else if 9 = 4 then if (leap_year:num->bool) (y:num)
                         then 91
                         else 90
      else if 9 = 5 then if (leap_year:num->bool) (y:num)
                         then 121
                         else 120
      else if 9 = 6 then if (leap_year:num->bool) (y:num)
                         then 152
                         else 151
      else if 9 = 7 then if (leap_year:num->bool) (y:num)
                         then 182
                         else 181
      else if 9 = 8 then if (leap_year:num->bool) (y:num)
                         then 213
                         else 212
      else if (leap_year:num->bool) (y:num) then 244
      else 243) +
     (if 9 = 1 then 31
      else if 9 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 9 = 3 then 31
      else if 9 = 4 then 30
      else if 9 = 5 then 31
      else if 9 = 6 then 30
      else if 9 = 7 then 31
      else if 9 = 8 then 31
      else 30)) /\
    (1 <= 10
    ==> (if 10 + 1 <= 1 then 0
      else if 10 + 1 = 2 then 31
      else if 10 + 1 = 3 then if (leap_year:num->bool) (y:num)
                              then 60
                              else 59
      else if 10 + 1 = 4 then if (leap_year:num->bool) (y:num)
                              then 91
                              else 90
      else if 10 + 1 = 5 then if (leap_year:num->bool) (y:num)
                              then 121
                              else 120
      else if 10 + 1 = 6 then if (leap_year:num->bool) (y:num)
                              then 152
                              else 151
      else if 10 + 1 = 7 then if (leap_year:num->bool) (y:num)
                              then 182
                              else 181
      else if 10 + 1 = 8 then if (leap_year:num->bool) (y:num)
                              then 213
                              else 212
      else if 10 + 1 = 9 then if (leap_year:num->bool) (y:num)
                              then 244
                              else 243
      else if 10 + 1 = 10 then if (leap_year:num->bool) (y:num)
                               then 274
                               else 273
      else if 10 + 1 = 11 then if (leap_year:num->bool) (y:num)
                               then 305
                               else 304
      else if 10 + 1 = 12 then if (leap_year:num->bool) (y:num)
                               then 335
                               else 334
      else if (leap_year:num->bool) (y:num) then 366
      else 365) =
     (if 10 <= 1 then 0
      else if 10 = 2 then 31
      else if 10 = 3 then if (leap_year:num->bool) (y:num)
                          then 60
                          else 59
      else if 10 = 4 then if (leap_year:num->bool) (y:num)
                          then 91
                          else 90
      else if 10 = 5 then if (leap_year:num->bool) (y:num)
                          then 121
                          else 120
      else if 10 = 6 then if (leap_year:num->bool) (y:num)
                          then 152
                          else 151
      else if 10 = 7 then if (leap_year:num->bool) (y:num)
                          then 182
                          else 181
      else if 10 = 8 then if (leap_year:num->bool) (y:num)
                          then 213
                          else 212
      else if 10 = 9 then if (leap_year:num->bool) (y:num)
                          then 244
                          else 243
      else if (leap_year:num->bool) (y:num) then 274
      else 273) +
     (if 10 = 1 then 31
      else if 10 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 10 = 3 then 31
      else if 10 = 4 then 30
      else if 10 = 5 then 31
      else if 10 = 6 then 30
      else if 10 = 7 then 31
      else if 10 = 8 then 31
      else if 10 = 9 then 30
      else 31)) /\
    (1 <= 11
    ==> (if 11 + 1 <= 1 then 0
      else if 11 + 1 = 2 then 31
      else if 11 + 1 = 3 then if (leap_year:num->bool) (y:num)
                              then 60
                              else 59
      else if 11 + 1 = 4 then if (leap_year:num->bool) (y:num)
                              then 91
                              else 90
      else if 11 + 1 = 5 then if (leap_year:num->bool) (y:num)
                              then 121
                              else 120
      else if 11 + 1 = 6 then if (leap_year:num->bool) (y:num)
                              then 152
                              else 151
      else if 11 + 1 = 7 then if (leap_year:num->bool) (y:num)
                              then 182
                              else 181
      else if 11 + 1 = 8 then if (leap_year:num->bool) (y:num)
                              then 213
                              else 212
      else if 11 + 1 = 9 then if (leap_year:num->bool) (y:num)
                              then 244
                              else 243
      else if 11 + 1 = 10 then if (leap_year:num->bool) (y:num)
                               then 274
                               else 273
      else if 11 + 1 = 11 then if (leap_year:num->bool) (y:num)
                               then 305
                               else 304
      else if 11 + 1 = 12 then if (leap_year:num->bool) (y:num)
                               then 335
                               else 334
      else if (leap_year:num->bool) (y:num) then 366
      else 365) =
     (if 11 <= 1 then 0
      else if 11 = 2 then 31
      else if 11 = 3 then if (leap_year:num->bool) (y:num)
                          then 60
                          else 59
      else if 11 = 4 then if (leap_year:num->bool) (y:num)
                          then 91
                          else 90
      else if 11 = 5 then if (leap_year:num->bool) (y:num)
                          then 121
                          else 120
      else if 11 = 6 then if (leap_year:num->bool) (y:num)
                          then 152
                          else 151
      else if 11 = 7 then if (leap_year:num->bool) (y:num)
                          then 182
                          else 181
      else if 11 = 8 then if (leap_year:num->bool) (y:num)
                          then 213
                          else 212
      else if 11 = 9 then if (leap_year:num->bool) (y:num)
                          then 244
                          else 243
      else if 11 = 10 then if (leap_year:num->bool) (y:num)
                           then 274
                           else 273
      else if (leap_year:num->bool) (y:num) then 305
      else 304) +
     (if 11 = 1 then 31
      else if 11 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 11 = 3 then 31
      else if 11 = 4 then 30
      else if 11 = 5 then 31
      else if 11 = 6 then 30
      else if 11 = 7 then 31
      else if 11 = 8 then 31
      else if 11 = 9 then 30
      else if 11 = 10 then 31
      else 30)) /\
    (1 <= 12
    ==> (if 12 + 1 <= 1 then 0
      else if 12 + 1 = 2 then 31
      else if 12 + 1 = 3 then if (leap_year:num->bool) (y:num)
                              then 60
                              else 59
      else if 12 + 1 = 4 then if (leap_year:num->bool) (y:num)
                              then 91
                              else 90
      else if 12 + 1 = 5 then if (leap_year:num->bool) (y:num)
                              then 121
                              else 120
      else if 12 + 1 = 6 then if (leap_year:num->bool) (y:num)
                              then 152
                              else 151
      else if 12 + 1 = 7 then if (leap_year:num->bool) (y:num)
                              then 182
                              else 181
      else if 12 + 1 = 8 then if (leap_year:num->bool) (y:num)
                              then 213
                              else 212
      else if 12 + 1 = 9 then if (leap_year:num->bool) (y:num)
                              then 244
                              else 243
      else if 12 + 1 = 10 then if (leap_year:num->bool) (y:num)
                               then 274
                               else 273
      else if 12 + 1 = 11 then if (leap_year:num->bool) (y:num)
                               then 305
                               else 304
      else if 12 + 1 = 12 then if (leap_year:num->bool) (y:num)
                               then 335
                               else 334
      else if (leap_year:num->bool) (y:num) then 366
      else 365) =
     (if 12 <= 1 then 0
      else if 12 = 2 then 31
      else if 12 = 3 then if (leap_year:num->bool) (y:num)
                          then 60
                          else 59
      else if 12 = 4 then if (leap_year:num->bool) (y:num)
                          then 91
                          else 90
      else if 12 = 5 then if (leap_year:num->bool) (y:num)
                          then 121
                          else 120
      else if 12 = 6 then if (leap_year:num->bool) (y:num)
                          then 152
                          else 151
      else if 12 = 7 then if (leap_year:num->bool) (y:num)
                          then 182
                          else 181
      else if 12 = 8 then if (leap_year:num->bool) (y:num)
                          then 213
                          else 212
      else if 12 = 9 then if (leap_year:num->bool) (y:num)
                          then 244
                          else 243
      else if 12 = 10 then if (leap_year:num->bool) (y:num)
                           then 274
                           else 273
      else if 12 = 11 then if (leap_year:num->bool) (y:num)
                           then 305
                           else 304
      else if (leap_year:num->bool) (y:num) then 335
      else 334) +
     (if 12 = 1 then 31
      else if 12 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 12 = 3 then 31
      else if 12 = 4 then 30
      else if 12 = 5 then 31
      else if 12 = 6 then 30
      else if 12 = 7 then 31
      else if 12 = 8 then 31
      else if 12 = 9 then 30
      else if 12 = 10 then 31
      else if 12 = 11 then 30
      else 31)) [3] by ARITH_TAC;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [cumdays_before; days_in_month]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MONTH_CASES_TAC),2;
|miz}));;

(* Days in year equals sum of all monthly days *)
let DAYS_IN_YEAR_SUM = Miz3_inline.prove
 (`!y. days_in_year y = cumdays_before y 13`,
  ("@binding:Examples/doomsday.ml:141:4:DAYS_IN_YEAR_SUM:0", {miz|!(y:num).
    (days_in_year:num->num) (y:num) =
    (cumdays_before:num->num->num) (y:num) 13 [1]
proof
  let y be num;
  (if (leap_year:num->bool) (y:num) then 366 else 365) =
  (if 13 <= 1 then 0
   else if 13 = 2 then 31
   else if 13 = 3 then if (leap_year:num->bool) (y:num) then 60 else 59
   else if 13 = 4 then if (leap_year:num->bool) (y:num) then 91 else 90
   else if 13 = 5 then if (leap_year:num->bool) (y:num)
                       then 121
                       else 120
   else if 13 = 6 then if (leap_year:num->bool) (y:num)
                       then 152
                       else 151
   else if 13 = 7 then if (leap_year:num->bool) (y:num)
                       then 182
                       else 181
   else if 13 = 8 then if (leap_year:num->bool) (y:num)
                       then 213
                       else 212
   else if 13 = 9 then if (leap_year:num->bool) (y:num)
                       then 244
                       else 243
   else if 13 = 10 then if (leap_year:num->bool) (y:num)
                        then 274
                        else 273
   else if 13 = 11 then if (leap_year:num->bool) (y:num)
                        then 305
                        else 304
   else if 13 = 12 then if (leap_year:num->bool) (y:num)
                        then 335
                        else 334
   else if (leap_year:num->bool) (y:num) then 366
   else 365) [2] by CONV_TAC NUM_REDUCE_CONV;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [days_in_year; cumdays_before]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cumulative days: total days from year 0 to start of year y                *)
(* ------------------------------------------------------------------------- *)

let cumulative_days = define
 `cumulative_days 0 = 0 /\
  cumulative_days (SUC y) = cumulative_days y + days_in_year y`;;

(* ------------------------------------------------------------------------- *)
(* Day number: absolute day count from epoch                                 *)
(* ------------------------------------------------------------------------- *)

let day_number = new_definition
 `day_number y m d = cumulative_days y + day_of_year y m d`;;

(* ------------------------------------------------------------------------- *)
(* Day of week: 0=Sun, 1=Mon, 2=Tue, 3=Wed, 4=Thu, 5=Fri, 6=Sat              *)
(* Epoch calibration: +5 makes Jan 1, year 0 = Saturday (6)                  *)
(* ------------------------------------------------------------------------- *)

let day_of_week = new_definition
 `day_of_week y m d = (day_number y m d + 5) MOD 7`;;

(* ========================================================================= *)
(* Part 3: Doomsday algorithm definitions                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Doomsday dates: the day of the month that is a "doomsday" for each        *)
(* month. These all fall on the same day of the week within any given year.  *)
(* ------------------------------------------------------------------------- *)

let doomsday_date = new_definition
 `doomsday_date y m =
    if m = 1 then (if leap_year y then 4 else 3)
    else if m = 2 then (if leap_year y then 29 else 28)
    else if m = 3 then 7
    else if m = 4 then 4
    else if m = 5 then 9
    else if m = 6 then 6
    else if m = 7 then 11
    else if m = 8 then 8
    else if m = 9 then 5
    else if m = 10 then 10
    else if m = 11 then 7
    else 12`;;

(* ------------------------------------------------------------------------- *)
(* Century anchor: the doomsday for the first year of each century           *)
(* ------------------------------------------------------------------------- *)

let century_anchor = new_definition
 `century_anchor c = (5 * (c MOD 4) + 2) MOD 7`;;

(* ------------------------------------------------------------------------- *)
(* The Doomsday algorithm: computes the day of the week for the doomsday     *)
(* of any year.                                                              *)
(* ------------------------------------------------------------------------- *)

let doomsday = new_definition
 `doomsday y =
    (century_anchor (y DIV 100) + y MOD 100 + (y MOD 100) DIV 4) MOD 7`;;

(* ========================================================================= *)
(* Part 4: Key lemmas and main correctness proof                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* All doomsday dates are valid                                              *)
(* ------------------------------------------------------------------------- *)

let VALID_DOOMSDAY = Miz3_inline.prove
 (`!y m. 1 <= m /\ m <= 12 ==> valid_date(y, m, doomsday_date y m)`,
  ("@binding:Examples/doomsday.ml:218:4:VALID_DOOMSDAY:0", {miz|!(y:num) (m:num).
    1 <= (m:num) /\ (m:num) <= 12
    ==> (valid_date:num#num#num->bool)
        ((y:num),(m:num),(doomsday_date:num->num->num) (y:num) (m:num)) [1]
proof
  !(y:num).
      (1 <= 0
       ==> (valid_date:num#num#num->bool)
           ((y:num),0,(doomsday_date:num->num->num) (y:num) 0)) /\
      (1 <= 1
       ==> (valid_date:num#num#num->bool)
           ((y:num),1,(doomsday_date:num->num->num) (y:num) 1)) /\
      (1 <= 2
       ==> (valid_date:num#num#num->bool)
           ((y:num),2,(doomsday_date:num->num->num) (y:num) 2)) /\
      (1 <= 3
       ==> (valid_date:num#num#num->bool)
           ((y:num),3,(doomsday_date:num->num->num) (y:num) 3)) /\
      (1 <= 4
       ==> (valid_date:num#num#num->bool)
           ((y:num),4,(doomsday_date:num->num->num) (y:num) 4)) /\
      (1 <= 5
       ==> (valid_date:num#num#num->bool)
           ((y:num),5,(doomsday_date:num->num->num) (y:num) 5)) /\
      (1 <= 6
       ==> (valid_date:num#num#num->bool)
           ((y:num),6,(doomsday_date:num->num->num) (y:num) 6)) /\
      (1 <= 7
       ==> (valid_date:num#num#num->bool)
           ((y:num),7,(doomsday_date:num->num->num) (y:num) 7)) /\
      (1 <= 8
       ==> (valid_date:num#num#num->bool)
           ((y:num),8,(doomsday_date:num->num->num) (y:num) 8)) /\
      (1 <= 9
       ==> (valid_date:num#num#num->bool)
           ((y:num),9,(doomsday_date:num->num->num) (y:num) 9)) /\
      (1 <= 10
       ==> (valid_date:num#num#num->bool)
           ((y:num),10,(doomsday_date:num->num->num) (y:num) 10)) /\
      (1 <= 11
       ==> (valid_date:num#num#num->bool)
           ((y:num),11,(doomsday_date:num->num->num) (y:num) 11)) /\
      (1 <= 12
       ==> (valid_date:num#num#num->bool)
           ((y:num),12,(doomsday_date:num->num->num) (y:num) 12)) [2]
  proof
    let y be num;
    (1 <= 0
    ==> 1 <= 0 /\
     0 <= 12 /\
     1 <=
     (if 0 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 0 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 0 = 3 then 7
      else if 0 = 4 then 4
      else if 0 = 5 then 9
      else if 0 = 6 then 6
      else if 0 = 7 then 11
      else if 0 = 8 then 8
      else if 0 = 9 then 5
      else if 0 = 10 then 10
      else if 0 = 11 then 7
      else 12) /\
     (if 0 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 0 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 0 = 3 then 7
      else if 0 = 4 then 4
      else if 0 = 5 then 9
      else if 0 = 6 then 6
      else if 0 = 7 then 11
      else if 0 = 8 then 8
      else if 0 = 9 then 5
      else if 0 = 10 then 10
      else if 0 = 11 then 7
      else 12) <=
     (if 0 = 1 then 31
      else if 0 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 0 = 3 then 31
      else if 0 = 4 then 30
      else if 0 = 5 then 31
      else if 0 = 6 then 30
      else if 0 = 7 then 31
      else if 0 = 8 then 31
      else if 0 = 9 then 30
      else if 0 = 10 then 31
      else if 0 = 11 then 30
      else if 0 = 12 then 31
      else 0)) /\
    (1 <= 1
    ==> 1 <= 1 /\
     1 <= 12 /\
     1 <= (if (leap_year:num->bool) (y:num) then 4 else 3) /\
     (if (leap_year:num->bool) (y:num) then 4 else 3) <= 31) /\
    (1 <= 2
    ==> 1 <= 2 /\
     2 <= 12 /\
     1 <=
     (if 2 = 1
      then if (leap_year:num->bool) (y:num) then 4 else 3
      else if (leap_year:num->bool) (y:num) then 29 else 28) /\
     (if 2 = 1
      then if (leap_year:num->bool) (y:num) then 4 else 3
      else if (leap_year:num->bool) (y:num) then 29 else 28) <=
     (if 2 = 1
      then 31
      else if (leap_year:num->bool) (y:num) then 29 else 28)) /\
    (1 <= 3
    ==> 1 <= 3 /\
     3 <= 12 /\
     1 <=
     (if 3 = 1
      then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 3 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else 7) /\
     (if 3 = 1
      then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 3 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else 7) <=
     (if 3 = 1
      then 31
      else if 3 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else 31)) /\
    (1 <= 4
    ==> 1 <= 4 /\
     4 <= 12 /\
     1 <=
     (if 4 = 1
      then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 4 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else if 4 = 3 then 7 else 4) /\
     (if 4 = 1
      then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 4 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else if 4 = 3 then 7 else 4) <=
     (if 4 = 1
      then 31
      else if 4 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else if 4 = 3 then 31 else 30)) /\
    (1 <= 5
    ==> 1 <= 5 /\
     5 <= 12 /\
     1 <=
     (if 5 = 1
      then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 5 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else if 5 = 3 then 7 else if 5 = 4 then 4 else 9) /\
     (if 5 = 1
      then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 5 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else if 5 = 3 then 7 else if 5 = 4 then 4 else 9) <=
     (if 5 = 1
      then 31
      else if 5 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else if 5 = 3 then 31 else if 5 = 4 then 30 else 31)) /\
    (1 <= 6
    ==> 1 <= 6 /\
     6 <= 12 /\
     1 <=
     (if 6 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 6 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 6 = 3 then 7
      else if 6 = 4 then 4
      else if 6 = 5 then 9
      else 6) /\
     (if 6 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 6 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 6 = 3 then 7
      else if 6 = 4 then 4
      else if 6 = 5 then 9
      else 6) <=
     (if 6 = 1 then 31
      else if 6 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 6 = 3 then 31
      else if 6 = 4 then 30
      else if 6 = 5 then 31
      else 30)) /\
    (1 <= 7
    ==> 1 <= 7 /\
     7 <= 12 /\
     1 <=
     (if 7 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 7 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 7 = 3 then 7
      else if 7 = 4 then 4
      else if 7 = 5 then 9
      else if 7 = 6 then 6
      else 11) /\
     (if 7 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 7 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 7 = 3 then 7
      else if 7 = 4 then 4
      else if 7 = 5 then 9
      else if 7 = 6 then 6
      else 11) <=
     (if 7 = 1 then 31
      else if 7 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 7 = 3 then 31
      else if 7 = 4 then 30
      else if 7 = 5 then 31
      else if 7 = 6 then 30
      else 31)) /\
    (1 <= 8
    ==> 1 <= 8 /\
     8 <= 12 /\
     1 <=
     (if 8 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 8 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 8 = 3 then 7
      else if 8 = 4 then 4
      else if 8 = 5 then 9
      else if 8 = 6 then 6
      else if 8 = 7 then 11
      else 8) /\
     (if 8 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 8 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 8 = 3 then 7
      else if 8 = 4 then 4
      else if 8 = 5 then 9
      else if 8 = 6 then 6
      else if 8 = 7 then 11
      else 8) <=
     (if 8 = 1 then 31
      else if 8 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 8 = 3 then 31
      else if 8 = 4 then 30
      else if 8 = 5 then 31
      else if 8 = 6 then 30
      else if 8 = 7 then 31
      else 31)) /\
    (1 <= 9
    ==> 1 <= 9 /\
     9 <= 12 /\
     1 <=
     (if 9 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 9 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 9 = 3 then 7
      else if 9 = 4 then 4
      else if 9 = 5 then 9
      else if 9 = 6 then 6
      else if 9 = 7 then 11
      else if 9 = 8 then 8
      else 5) /\
     (if 9 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 9 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 9 = 3 then 7
      else if 9 = 4 then 4
      else if 9 = 5 then 9
      else if 9 = 6 then 6
      else if 9 = 7 then 11
      else if 9 = 8 then 8
      else 5) <=
     (if 9 = 1 then 31
      else if 9 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 9 = 3 then 31
      else if 9 = 4 then 30
      else if 9 = 5 then 31
      else if 9 = 6 then 30
      else if 9 = 7 then 31
      else if 9 = 8 then 31
      else 30)) /\
    (1 <= 10
    ==> 1 <= 10 /\
     10 <= 12 /\
     1 <=
     (if 10 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 10 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 10 = 3 then 7
      else if 10 = 4 then 4
      else if 10 = 5 then 9
      else if 10 = 6 then 6
      else if 10 = 7 then 11
      else if 10 = 8 then 8
      else if 10 = 9 then 5
      else 10) /\
     (if 10 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 10 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 10 = 3 then 7
      else if 10 = 4 then 4
      else if 10 = 5 then 9
      else if 10 = 6 then 6
      else if 10 = 7 then 11
      else if 10 = 8 then 8
      else if 10 = 9 then 5
      else 10) <=
     (if 10 = 1 then 31
      else if 10 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 10 = 3 then 31
      else if 10 = 4 then 30
      else if 10 = 5 then 31
      else if 10 = 6 then 30
      else if 10 = 7 then 31
      else if 10 = 8 then 31
      else if 10 = 9 then 30
      else 31)) /\
    (1 <= 11
    ==> 1 <= 11 /\
     11 <= 12 /\
     1 <=
     (if 11 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 11 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 11 = 3 then 7
      else if 11 = 4 then 4
      else if 11 = 5 then 9
      else if 11 = 6 then 6
      else if 11 = 7 then 11
      else if 11 = 8 then 8
      else if 11 = 9 then 5
      else if 11 = 10 then 10
      else 7) /\
     (if 11 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 11 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 11 = 3 then 7
      else if 11 = 4 then 4
      else if 11 = 5 then 9
      else if 11 = 6 then 6
      else if 11 = 7 then 11
      else if 11 = 8 then 8
      else if 11 = 9 then 5
      else if 11 = 10 then 10
      else 7) <=
     (if 11 = 1 then 31
      else if 11 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 11 = 3 then 31
      else if 11 = 4 then 30
      else if 11 = 5 then 31
      else if 11 = 6 then 30
      else if 11 = 7 then 31
      else if 11 = 8 then 31
      else if 11 = 9 then 30
      else if 11 = 10 then 31
      else 30)) /\
    (1 <= 12
    ==> 1 <= 12 /\
     12 <= 12 /\
     1 <=
     (if 12 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 12 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 12 = 3 then 7
      else if 12 = 4 then 4
      else if 12 = 5 then 9
      else if 12 = 6 then 6
      else if 12 = 7 then 11
      else if 12 = 8 then 8
      else if 12 = 9 then 5
      else if 12 = 10 then 10
      else if 12 = 11 then 7
      else 12) /\
     (if 12 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 12 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 12 = 3 then 7
      else if 12 = 4 then 4
      else if 12 = 5 then 9
      else if 12 = 6 then 6
      else if 12 = 7 then 11
      else if 12 = 8 then 8
      else if 12 = 9 then 5
      else if 12 = 10 then 10
      else if 12 = 11 then 7
      else 12) <=
     (if 12 = 1 then 31
      else if 12 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 12 = 3 then 31
      else if 12 = 4 then 30
      else if 12 = 5 then 31
      else if 12 = 6 then 30
      else if 12 = 7 then 31
      else if 12 = 8 then 31
      else if 12 = 9 then 30
      else if 12 = 10 then 31
      else if 12 = 11 then 30
      else 31)) [3] by ARITH_TAC;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valid_date; doomsday_date; days_in_month]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MONTH_CASES_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Helper: equal MOD propagates through addition                             *)
(* ------------------------------------------------------------------------- *)

let MOD_ADD_EQ_COMPAT = Miz3_inline.prove
 (`!a b c n. a MOD n = b MOD n ==> (c + a) MOD n = (c + b) MOD n`,
  ("@binding:Examples/doomsday.ml:228:4:MOD_ADD_EQ_COMPAT:0", {miz|!(a:num) (b:num) (c:num) (n:num).
    (a:num) MOD (n:num) = (b:num) MOD (n:num)
    ==> ((c:num) + (a:num)) MOD (n:num) =
        ((c:num) + (b:num)) MOD (n:num) [1]
proof
  !(a:num) (c:num) (b:num) (n:num).
      (a:num) MOD (n:num) = (b:num) MOD (n:num)
      ==> ((c:num) + (a:num)) MOD (n:num) =
          ((c:num) + (b:num)) MOD (n:num) [2]
  proof
    let a c b n be num;
    assume (a:num) MOD (n:num) = (b:num) MOD (n:num) [3];
    ((c:num) MOD (n:num) + (a:num) MOD (n:num)) MOD (n:num) =
    ((c:num) MOD (n:num) + (b:num) MOD (n:num)) MOD (n:num) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM MOD_ADD_MOD]),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Reference doomsday: the day-of-week value computed from cumulative_days   *)
(* ------------------------------------------------------------------------- *)

let year_doomsday = new_definition
 `year_doomsday y = (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7`;;

(* year_doomsday equals day_of_week of any doomsday date                     *)
let YEAR_DOOMSDAY_EQ_DOW = Miz3_inline.prove
 (`!y m. 1 <= m /\ m <= 12 ==>
         day_of_week y m (doomsday_date y m) = year_doomsday y`,
  ("@binding:Examples/doomsday.ml:242:4:YEAR_DOOMSDAY_EQ_DOW:0", {miz|!(y:num) (m:num).
    1 <= (m:num) /\ (m:num) <= 12
    ==> (day_of_week:num->num->num->num) (y:num) (m:num)
        ((doomsday_date:num->num->num) (y:num) (m:num)) =
        (year_doomsday:num->num) (y:num) [1]
proof
  !(y:num).
      (1 <= 0
       ==> (day_of_week:num->num->num->num) (y:num) 0
           ((doomsday_date:num->num->num) (y:num) 0) =
           (year_doomsday:num->num) (y:num)) /\
      (1 <= 1
       ==> (day_of_week:num->num->num->num) (y:num) 1
           ((doomsday_date:num->num->num) (y:num) 1) =
           (year_doomsday:num->num) (y:num)) /\
      (1 <= 2
       ==> (day_of_week:num->num->num->num) (y:num) 2
           ((doomsday_date:num->num->num) (y:num) 2) =
           (year_doomsday:num->num) (y:num)) /\
      (1 <= 3
       ==> (day_of_week:num->num->num->num) (y:num) 3
           ((doomsday_date:num->num->num) (y:num) 3) =
           (year_doomsday:num->num) (y:num)) /\
      (1 <= 4
       ==> (day_of_week:num->num->num->num) (y:num) 4
           ((doomsday_date:num->num->num) (y:num) 4) =
           (year_doomsday:num->num) (y:num)) /\
      (1 <= 5
       ==> (day_of_week:num->num->num->num) (y:num) 5
           ((doomsday_date:num->num->num) (y:num) 5) =
           (year_doomsday:num->num) (y:num)) /\
      (1 <= 6
       ==> (day_of_week:num->num->num->num) (y:num) 6
           ((doomsday_date:num->num->num) (y:num) 6) =
           (year_doomsday:num->num) (y:num)) /\
      (1 <= 7
       ==> (day_of_week:num->num->num->num) (y:num) 7
           ((doomsday_date:num->num->num) (y:num) 7) =
           (year_doomsday:num->num) (y:num)) /\
      (1 <= 8
       ==> (day_of_week:num->num->num->num) (y:num) 8
           ((doomsday_date:num->num->num) (y:num) 8) =
           (year_doomsday:num->num) (y:num)) /\
      (1 <= 9
       ==> (day_of_week:num->num->num->num) (y:num) 9
           ((doomsday_date:num->num->num) (y:num) 9) =
           (year_doomsday:num->num) (y:num)) /\
      (1 <= 10
       ==> (day_of_week:num->num->num->num) (y:num) 10
           ((doomsday_date:num->num->num) (y:num) 10) =
           (year_doomsday:num->num) (y:num)) /\
      (1 <= 11
       ==> (day_of_week:num->num->num->num) (y:num) 11
           ((doomsday_date:num->num->num) (y:num) 11) =
           (year_doomsday:num->num) (y:num)) /\
      (1 <= 12
       ==> (day_of_week:num->num->num->num) (y:num) 12
           ((doomsday_date:num->num->num) (y:num) 12) =
           (year_doomsday:num->num) (y:num)) [2]
  proof
    let y be num;
    (leap_year:num->bool) (y:num)
    ==> (((cumulative_days:num->num) (y:num) + 0 + 4) + 5) MOD 7 =
        ((cumulative_days:num->num) (y:num) +
         (if (T:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          31 +
          (if (T:bool) then 29 else 28)) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (T:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (T:bool) then 60 else 59) +
          7) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (T:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (T:bool) then 91 else 90) +
          4) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (T:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (T:bool) then 121 else 120) +
          9) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (T:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (T:bool) then 152 else 151) +
          6) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (T:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (T:bool) then 182 else 181) +
          11) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (T:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (T:bool) then 213 else 212) +
          8) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (T:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (T:bool) then 244 else 243) +
          5) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (T:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (T:bool) then 274 else 273) +
          10) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (T:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (T:bool) then 305 else 304) +
          7) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (T:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (T:bool) then 335 else 334) +
          12) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (T:bool) then 2 else 1)) MOD
        7 [3]
    proof
      assume (leap_year:num->bool) (y:num) [4];
      ((cumulative_days:num->num) (y:num) MOD 7 + 9 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 2 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 65 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 2 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 72 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 2 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 100 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 2 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 135 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 2 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 163 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 2 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 198 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 2 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 226 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 2 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 254 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 2 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 289 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 2 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 317 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 2 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 352 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 2 MOD 7) MOD 7 [5]
        by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),4;
      ((cumulative_days:num->num) (y:num) + 9) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 65) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 72) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 100) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 135) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 163) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 198) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 226) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 254) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 289) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 317) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 352) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 [6]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM MOD_ADD_MOD]),4,5;
      ((cumulative_days:num->num) (y:num) + 4 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 60 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 67 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 95 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 130 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 158 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 193 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 221 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 249 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 284 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 312 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 347 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 [7]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),4,6;
      (((cumulative_days:num->num) (y:num) + 4) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 60) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 67) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 95) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 130) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 158) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 193) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 221) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 249) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 284) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 312) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 347) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM ADD_ASSOC]),4,7;
      (((cumulative_days:num->num) (y:num) + 0 + 4) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 31 + 29) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 60 + 7) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 91 + 4) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 121 + 9) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 152 + 6) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 182 + 11) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 213 + 8) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 244 + 5) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 274 + 10) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 305 + 7) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 335 + 12) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 2) MOD 7 [9]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),4,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,9;
    ~(leap_year:num->bool) (y:num)
    ==> (((cumulative_days:num->num) (y:num) + 0 + 3) + 5) MOD 7 =
        ((cumulative_days:num->num) (y:num) +
         (if (F:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          31 +
          (if (F:bool) then 29 else 28)) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (F:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (F:bool) then 60 else 59) +
          7) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (F:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (F:bool) then 91 else 90) +
          4) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (F:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (F:bool) then 121 else 120) +
          9) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (F:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (F:bool) then 152 else 151) +
          6) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (F:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (F:bool) then 182 else 181) +
          11) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (F:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (F:bool) then 213 else 212) +
          8) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (F:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (F:bool) then 244 else 243) +
          5) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (F:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (F:bool) then 274 else 273) +
          10) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (F:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (F:bool) then 305 else 304) +
          7) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (F:bool) then 2 else 1)) MOD
        7 /\
        (((cumulative_days:num->num) (y:num) +
          (if (F:bool) then 335 else 334) +
          12) +
         5) MOD
        7 =
        ((cumulative_days:num->num) (y:num) +
         (if (F:bool) then 2 else 1)) MOD
        7 [10]
    proof
      assume ~(leap_year:num->bool) (y:num) [11];
      ((cumulative_days:num->num) (y:num) MOD 7 + 8 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 1 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 64 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 1 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 71 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 1 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 99 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 1 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 134 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 1 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 162 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 1 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 197 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 1 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 225 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 1 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 253 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 1 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 288 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 1 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 316 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 1 MOD 7) MOD 7 /\
      ((cumulative_days:num->num) (y:num) MOD 7 + 351 MOD 7) MOD 7 =
      ((cumulative_days:num->num) (y:num) MOD 7 + 1 MOD 7) MOD 7 [12]
        by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),11;
      ((cumulative_days:num->num) (y:num) + 8) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 64) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 71) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 99) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 134) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 162) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 197) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 225) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 253) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 288) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 316) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 351) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 [13]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM MOD_ADD_MOD]),11,12;
      ((cumulative_days:num->num) (y:num) + 3 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 59 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 66 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 94 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 129 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 157 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 192 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 220 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 248 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 283 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 311 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      ((cumulative_days:num->num) (y:num) + 346 + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 [14]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),11,13;
      (((cumulative_days:num->num) (y:num) + 3) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 59) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 66) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 94) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 129) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 157) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 192) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 220) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 248) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 283) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 311) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 346) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 [15]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM ADD_ASSOC]),11,14;
      (((cumulative_days:num->num) (y:num) + 0 + 3) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 31 + 28) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 59 + 7) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 90 + 4) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 120 + 9) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 151 + 6) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 181 + 11) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 212 + 8) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 243 + 5) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 273 + 10) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 304 + 7) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 /\
      (((cumulative_days:num->num) (y:num) + 334 + 12) + 5) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 1) MOD 7 [16]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),11,15;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),11,16;
    (((cumulative_days:num->num) (y:num) +
      0 +
      (if (leap_year:num->bool) (y:num) then 4 else 3)) +
     5) MOD
    7 =
    ((cumulative_days:num->num) (y:num) +
     (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
    7 /\
    (((cumulative_days:num->num) (y:num) +
      31 +
      (if (leap_year:num->bool) (y:num) then 29 else 28)) +
     5) MOD
    7 =
    ((cumulative_days:num->num) (y:num) +
     (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
    7 /\
    (((cumulative_days:num->num) (y:num) +
      (if (leap_year:num->bool) (y:num) then 60 else 59) +
      7) +
     5) MOD
    7 =
    ((cumulative_days:num->num) (y:num) +
     (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
    7 /\
    (((cumulative_days:num->num) (y:num) +
      (if (leap_year:num->bool) (y:num) then 91 else 90) +
      4) +
     5) MOD
    7 =
    ((cumulative_days:num->num) (y:num) +
     (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
    7 /\
    (((cumulative_days:num->num) (y:num) +
      (if (leap_year:num->bool) (y:num) then 121 else 120) +
      9) +
     5) MOD
    7 =
    ((cumulative_days:num->num) (y:num) +
     (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
    7 /\
    (((cumulative_days:num->num) (y:num) +
      (if (leap_year:num->bool) (y:num) then 152 else 151) +
      6) +
     5) MOD
    7 =
    ((cumulative_days:num->num) (y:num) +
     (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
    7 /\
    (((cumulative_days:num->num) (y:num) +
      (if (leap_year:num->bool) (y:num) then 182 else 181) +
      11) +
     5) MOD
    7 =
    ((cumulative_days:num->num) (y:num) +
     (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
    7 /\
    (((cumulative_days:num->num) (y:num) +
      (if (leap_year:num->bool) (y:num) then 213 else 212) +
      8) +
     5) MOD
    7 =
    ((cumulative_days:num->num) (y:num) +
     (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
    7 /\
    (((cumulative_days:num->num) (y:num) +
      (if (leap_year:num->bool) (y:num) then 244 else 243) +
      5) +
     5) MOD
    7 =
    ((cumulative_days:num->num) (y:num) +
     (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
    7 /\
    (((cumulative_days:num->num) (y:num) +
      (if (leap_year:num->bool) (y:num) then 274 else 273) +
      10) +
     5) MOD
    7 =
    ((cumulative_days:num->num) (y:num) +
     (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
    7 /\
    (((cumulative_days:num->num) (y:num) +
      (if (leap_year:num->bool) (y:num) then 305 else 304) +
      7) +
     5) MOD
    7 =
    ((cumulative_days:num->num) (y:num) +
     (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
    7 /\
    (((cumulative_days:num->num) (y:num) +
      (if (leap_year:num->bool) (y:num) then 335 else 334) +
      12) +
     5) MOD
    7 =
    ((cumulative_days:num->num) (y:num) +
     (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
    7 [17] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,10;
    (1 <= 0
     ==> (((cumulative_days:num->num) (y:num) +
           (if 0 <= 1 then 0
            else if 0 = 2 then 31
            else if 0 = 3 then if (leap_year:num->bool) (y:num)
                               then 60
                               else 59
            else if 0 = 4 then if (leap_year:num->bool) (y:num)
                               then 91
                               else 90
            else if 0 = 5 then if (leap_year:num->bool) (y:num)
                               then 121
                               else 120
            else if 0 = 6 then if (leap_year:num->bool) (y:num)
                               then 152
                               else 151
            else if 0 = 7 then if (leap_year:num->bool) (y:num)
                               then 182
                               else 181
            else if 0 = 8 then if (leap_year:num->bool) (y:num)
                               then 213
                               else 212
            else if 0 = 9 then if (leap_year:num->bool) (y:num)
                               then 244
                               else 243
            else if 0 = 10 then if (leap_year:num->bool) (y:num)
                                then 274
                                else 273
            else if 0 = 11 then if (leap_year:num->bool) (y:num)
                                then 305
                                else 304
            else if 0 = 12 then if (leap_year:num->bool) (y:num)
                                then 335
                                else 334
            else if (leap_year:num->bool) (y:num) then 366
            else 365) +
           (if 0 = 1 then if (leap_year:num->bool) (y:num)
                          then 4
                          else 3
            else if 0 = 2 then if (leap_year:num->bool) (y:num)
                               then 29
                               else 28
            else if 0 = 3 then 7
            else if 0 = 4 then 4
            else if 0 = 5 then 9
            else if 0 = 6 then 6
            else if 0 = 7 then 11
            else if 0 = 8 then 8
            else if 0 = 9 then 5
            else if 0 = 10 then 10
            else if 0 = 11 then 7
            else 12)) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 1
     ==> (((cumulative_days:num->num) (y:num) +
           (if 1 <= 1 then 0
            else if 1 = 2 then 31
            else if 1 = 3 then if (leap_year:num->bool) (y:num)
                               then 60
                               else 59
            else if 1 = 4 then if (leap_year:num->bool) (y:num)
                               then 91
                               else 90
            else if 1 = 5 then if (leap_year:num->bool) (y:num)
                               then 121
                               else 120
            else if 1 = 6 then if (leap_year:num->bool) (y:num)
                               then 152
                               else 151
            else if 1 = 7 then if (leap_year:num->bool) (y:num)
                               then 182
                               else 181
            else if 1 = 8 then if (leap_year:num->bool) (y:num)
                               then 213
                               else 212
            else if 1 = 9 then if (leap_year:num->bool) (y:num)
                               then 244
                               else 243
            else if 1 = 10 then if (leap_year:num->bool) (y:num)
                                then 274
                                else 273
            else if 1 = 11 then if (leap_year:num->bool) (y:num)
                                then 305
                                else 304
            else if 1 = 12 then if (leap_year:num->bool) (y:num)
                                then 335
                                else 334
            else if (leap_year:num->bool) (y:num) then 366
            else 365) +
           (if (leap_year:num->bool) (y:num) then 4 else 3)) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 2
     ==> (((cumulative_days:num->num) (y:num) +
           (if 2 <= 1 then 0 else 31) +
           (if 2 = 1
            then if (leap_year:num->bool) (y:num) then 4 else 3
            else if (leap_year:num->bool) (y:num) then 29 else 28)) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 3
     ==> (((cumulative_days:num->num) (y:num) +
           (if 3 <= 1
            then 0
            else if 3 = 2
                 then 31
                 else if (leap_year:num->bool) (y:num) then 60 else 59) +
           (if 3 = 1
            then if (leap_year:num->bool) (y:num) then 4 else 3
            else if 3 = 2
                 then if (leap_year:num->bool) (y:num) then 29 else 28
                 else 7)) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 4
     ==> (((cumulative_days:num->num) (y:num) +
           (if 4 <= 1
            then 0
            else if 4 = 2
                 then 31
                 else if 4 = 3
                      then if (leap_year:num->bool) (y:num)
                           then 60
                           else 59
                      else if (leap_year:num->bool) (y:num)
                           then 91
                           else 90) +
           (if 4 = 1
            then if (leap_year:num->bool) (y:num) then 4 else 3
            else if 4 = 2
                 then if (leap_year:num->bool) (y:num) then 29 else 28
                 else if 4 = 3 then 7 else 4)) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 5
     ==> (((cumulative_days:num->num) (y:num) +
           (if 5 <= 1 then 0
            else if 5 = 2 then 31
            else if 5 = 3 then if (leap_year:num->bool) (y:num)
                               then 60
                               else 59
            else if 5 = 4 then if (leap_year:num->bool) (y:num)
                               then 91
                               else 90
            else if (leap_year:num->bool) (y:num) then 121
            else 120) +
           (if 5 = 1
            then if (leap_year:num->bool) (y:num) then 4 else 3
            else if 5 = 2
                 then if (leap_year:num->bool) (y:num) then 29 else 28
                 else if 5 = 3 then 7 else if 5 = 4 then 4 else 9)) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 6
     ==> (((cumulative_days:num->num) (y:num) +
           (if 6 <= 1 then 0
            else if 6 = 2 then 31
            else if 6 = 3 then if (leap_year:num->bool) (y:num)
                               then 60
                               else 59
            else if 6 = 4 then if (leap_year:num->bool) (y:num)
                               then 91
                               else 90
            else if 6 = 5 then if (leap_year:num->bool) (y:num)
                               then 121
                               else 120
            else if (leap_year:num->bool) (y:num) then 152
            else 151) +
           (if 6 = 1 then if (leap_year:num->bool) (y:num)
                          then 4
                          else 3
            else if 6 = 2 then if (leap_year:num->bool) (y:num)
                               then 29
                               else 28
            else if 6 = 3 then 7
            else if 6 = 4 then 4
            else if 6 = 5 then 9
            else 6)) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 7
     ==> (((cumulative_days:num->num) (y:num) +
           (if 7 <= 1 then 0
            else if 7 = 2 then 31
            else if 7 = 3 then if (leap_year:num->bool) (y:num)
                               then 60
                               else 59
            else if 7 = 4 then if (leap_year:num->bool) (y:num)
                               then 91
                               else 90
            else if 7 = 5 then if (leap_year:num->bool) (y:num)
                               then 121
                               else 120
            else if 7 = 6 then if (leap_year:num->bool) (y:num)
                               then 152
                               else 151
            else if (leap_year:num->bool) (y:num) then 182
            else 181) +
           (if 7 = 1 then if (leap_year:num->bool) (y:num)
                          then 4
                          else 3
            else if 7 = 2 then if (leap_year:num->bool) (y:num)
                               then 29
                               else 28
            else if 7 = 3 then 7
            else if 7 = 4 then 4
            else if 7 = 5 then 9
            else if 7 = 6 then 6
            else 11)) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 8
     ==> (((cumulative_days:num->num) (y:num) +
           (if 8 <= 1 then 0
            else if 8 = 2 then 31
            else if 8 = 3 then if (leap_year:num->bool) (y:num)
                               then 60
                               else 59
            else if 8 = 4 then if (leap_year:num->bool) (y:num)
                               then 91
                               else 90
            else if 8 = 5 then if (leap_year:num->bool) (y:num)
                               then 121
                               else 120
            else if 8 = 6 then if (leap_year:num->bool) (y:num)
                               then 152
                               else 151
            else if 8 = 7 then if (leap_year:num->bool) (y:num)
                               then 182
                               else 181
            else if (leap_year:num->bool) (y:num) then 213
            else 212) +
           (if 8 = 1 then if (leap_year:num->bool) (y:num)
                          then 4
                          else 3
            else if 8 = 2 then if (leap_year:num->bool) (y:num)
                               then 29
                               else 28
            else if 8 = 3 then 7
            else if 8 = 4 then 4
            else if 8 = 5 then 9
            else if 8 = 6 then 6
            else if 8 = 7 then 11
            else 8)) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 9
     ==> (((cumulative_days:num->num) (y:num) +
           (if 9 <= 1 then 0
            else if 9 = 2 then 31
            else if 9 = 3 then if (leap_year:num->bool) (y:num)
                               then 60
                               else 59
            else if 9 = 4 then if (leap_year:num->bool) (y:num)
                               then 91
                               else 90
            else if 9 = 5 then if (leap_year:num->bool) (y:num)
                               then 121
                               else 120
            else if 9 = 6 then if (leap_year:num->bool) (y:num)
                               then 152
                               else 151
            else if 9 = 7 then if (leap_year:num->bool) (y:num)
                               then 182
                               else 181
            else if 9 = 8 then if (leap_year:num->bool) (y:num)
                               then 213
                               else 212
            else if (leap_year:num->bool) (y:num) then 244
            else 243) +
           (if 9 = 1 then if (leap_year:num->bool) (y:num)
                          then 4
                          else 3
            else if 9 = 2 then if (leap_year:num->bool) (y:num)
                               then 29
                               else 28
            else if 9 = 3 then 7
            else if 9 = 4 then 4
            else if 9 = 5 then 9
            else if 9 = 6 then 6
            else if 9 = 7 then 11
            else if 9 = 8 then 8
            else 5)) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 10
     ==> (((cumulative_days:num->num) (y:num) +
           (if 10 <= 1 then 0
            else if 10 = 2 then 31
            else if 10 = 3 then if (leap_year:num->bool) (y:num)
                                then 60
                                else 59
            else if 10 = 4 then if (leap_year:num->bool) (y:num)
                                then 91
                                else 90
            else if 10 = 5 then if (leap_year:num->bool) (y:num)
                                then 121
                                else 120
            else if 10 = 6 then if (leap_year:num->bool) (y:num)
                                then 152
                                else 151
            else if 10 = 7 then if (leap_year:num->bool) (y:num)
                                then 182
                                else 181
            else if 10 = 8 then if (leap_year:num->bool) (y:num)
                                then 213
                                else 212
            else if 10 = 9 then if (leap_year:num->bool) (y:num)
                                then 244
                                else 243
            else if (leap_year:num->bool) (y:num) then 274
            else 273) +
           (if 10 = 1 then if (leap_year:num->bool) (y:num)
                           then 4
                           else 3
            else if 10 = 2 then if (leap_year:num->bool) (y:num)
                                then 29
                                else 28
            else if 10 = 3 then 7
            else if 10 = 4 then 4
            else if 10 = 5 then 9
            else if 10 = 6 then 6
            else if 10 = 7 then 11
            else if 10 = 8 then 8
            else if 10 = 9 then 5
            else 10)) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 11
     ==> (((cumulative_days:num->num) (y:num) +
           (if 11 <= 1 then 0
            else if 11 = 2 then 31
            else if 11 = 3 then if (leap_year:num->bool) (y:num)
                                then 60
                                else 59
            else if 11 = 4 then if (leap_year:num->bool) (y:num)
                                then 91
                                else 90
            else if 11 = 5 then if (leap_year:num->bool) (y:num)
                                then 121
                                else 120
            else if 11 = 6 then if (leap_year:num->bool) (y:num)
                                then 152
                                else 151
            else if 11 = 7 then if (leap_year:num->bool) (y:num)
                                then 182
                                else 181
            else if 11 = 8 then if (leap_year:num->bool) (y:num)
                                then 213
                                else 212
            else if 11 = 9 then if (leap_year:num->bool) (y:num)
                                then 244
                                else 243
            else if 11 = 10 then if (leap_year:num->bool) (y:num)
                                 then 274
                                 else 273
            else if (leap_year:num->bool) (y:num) then 305
            else 304) +
           (if 11 = 1 then if (leap_year:num->bool) (y:num)
                           then 4
                           else 3
            else if 11 = 2 then if (leap_year:num->bool) (y:num)
                                then 29
                                else 28
            else if 11 = 3 then 7
            else if 11 = 4 then 4
            else if 11 = 5 then 9
            else if 11 = 6 then 6
            else if 11 = 7 then 11
            else if 11 = 8 then 8
            else if 11 = 9 then 5
            else if 11 = 10 then 10
            else 7)) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 12
     ==> (((cumulative_days:num->num) (y:num) +
           (if 12 <= 1 then 0
            else if 12 = 2 then 31
            else if 12 = 3 then if (leap_year:num->bool) (y:num)
                                then 60
                                else 59
            else if 12 = 4 then if (leap_year:num->bool) (y:num)
                                then 91
                                else 90
            else if 12 = 5 then if (leap_year:num->bool) (y:num)
                                then 121
                                else 120
            else if 12 = 6 then if (leap_year:num->bool) (y:num)
                                then 152
                                else 151
            else if 12 = 7 then if (leap_year:num->bool) (y:num)
                                then 182
                                else 181
            else if 12 = 8 then if (leap_year:num->bool) (y:num)
                                then 213
                                else 212
            else if 12 = 9 then if (leap_year:num->bool) (y:num)
                                then 244
                                else 243
            else if 12 = 10 then if (leap_year:num->bool) (y:num)
                                 then 274
                                 else 273
            else if 12 = 11 then if (leap_year:num->bool) (y:num)
                                 then 305
                                 else 304
            else if (leap_year:num->bool) (y:num) then 335
            else 334) +
           (if 12 = 1 then if (leap_year:num->bool) (y:num)
                           then 4
                           else 3
            else if 12 = 2 then if (leap_year:num->bool) (y:num)
                                then 29
                                else 28
            else if 12 = 3 then 7
            else if 12 = 4 then 4
            else if 12 = 5 then 9
            else if 12 = 6 then 6
            else if 12 = 7 then 11
            else if 12 = 8 then 8
            else if 12 = 9 then 5
            else if 12 = 10 then 10
            else if 12 = 11 then 7
            else 12)) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) [18] by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),17;
    (1 <= 0
     ==> (((cumulative_days:num->num) (y:num) +
           (cumdays_before:num->num->num) (y:num) 0 +
           (doomsday_date:num->num->num) (y:num) 0) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 1
     ==> (((cumulative_days:num->num) (y:num) +
           (cumdays_before:num->num->num) (y:num) 1 +
           (doomsday_date:num->num->num) (y:num) 1) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 2
     ==> (((cumulative_days:num->num) (y:num) +
           (cumdays_before:num->num->num) (y:num) 2 +
           (doomsday_date:num->num->num) (y:num) 2) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 3
     ==> (((cumulative_days:num->num) (y:num) +
           (cumdays_before:num->num->num) (y:num) 3 +
           (doomsday_date:num->num->num) (y:num) 3) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 4
     ==> (((cumulative_days:num->num) (y:num) +
           (cumdays_before:num->num->num) (y:num) 4 +
           (doomsday_date:num->num->num) (y:num) 4) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 5
     ==> (((cumulative_days:num->num) (y:num) +
           (cumdays_before:num->num->num) (y:num) 5 +
           (doomsday_date:num->num->num) (y:num) 5) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 6
     ==> (((cumulative_days:num->num) (y:num) +
           (cumdays_before:num->num->num) (y:num) 6 +
           (doomsday_date:num->num->num) (y:num) 6) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 7
     ==> (((cumulative_days:num->num) (y:num) +
           (cumdays_before:num->num->num) (y:num) 7 +
           (doomsday_date:num->num->num) (y:num) 7) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 8
     ==> (((cumulative_days:num->num) (y:num) +
           (cumdays_before:num->num->num) (y:num) 8 +
           (doomsday_date:num->num->num) (y:num) 8) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 9
     ==> (((cumulative_days:num->num) (y:num) +
           (cumdays_before:num->num->num) (y:num) 9 +
           (doomsday_date:num->num->num) (y:num) 9) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 10
     ==> (((cumulative_days:num->num) (y:num) +
           (cumdays_before:num->num->num) (y:num) 10 +
           (doomsday_date:num->num->num) (y:num) 10) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 11
     ==> (((cumulative_days:num->num) (y:num) +
           (cumdays_before:num->num->num) (y:num) 11 +
           (doomsday_date:num->num->num) (y:num) 11) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) /\
    (1 <= 12
     ==> (((cumulative_days:num->num) (y:num) +
           (cumdays_before:num->num->num) (y:num) 12 +
           (doomsday_date:num->num->num) (y:num) 12) +
          5) MOD
         7 =
         ((cumulative_days:num->num) (y:num) +
          (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
         7) [19]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [cumdays_before; doomsday_date]),18;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [day_of_week; day_number; year_doomsday; day_of_year]),19;
qed by MIZ3_HOL_BRANCHES [] 1 (MONTH_CASES_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Corollary: all doomsday dates in a year fall on the same weekday          *)
(* ------------------------------------------------------------------------- *)

let DOOMSDAY_SAME_WEEKDAY = Miz3_inline.prove
 (`!y m1 m2. 1 <= m1 /\ m1 <= 12 /\ 1 <= m2 /\ m2 <= 12 ==>
             day_of_week y m1 (doomsday_date y m1) =
             day_of_week y m2 (doomsday_date y m2)`,
  ("@binding:Examples/doomsday.ml:257:4:DOOMSDAY_SAME_WEEKDAY:0", {miz|!(y:num) (m1:num) (m2:num).
    1 <= (m1:num) /\ (m1:num) <= 12 /\ 1 <= (m2:num) /\ (m2:num) <= 12
    ==> (day_of_week:num->num->num->num) (y:num) (m1:num)
        ((doomsday_date:num->num->num) (y:num) (m1:num)) =
        (day_of_week:num->num->num->num) (y:num) (m2:num)
        ((doomsday_date:num->num->num) (y:num) (m2:num)) [1] by MESON_TAC [YEAR_DOOMSDAY_EQ_DOW];
|miz}));;

(* ========================================================================= *)
(* Part 5: Main correctness theorem -- year_doomsday y = doomsday y          *)
(* ========================================================================= *)

(* The proof strategy: decompose y = 100*c + t where t < 100.                *)
(* Show doomsday and year_doomsday satisfy the same recurrence within a      *)
(* century, then verify agreement at century boundaries using 400-year       *)
(* periodicity.                                                              *)

(* ------------------------------------------------------------------------- *)
(* Year-to-year step for year_doomsday (mod 7 shift)                         *)
(* ------------------------------------------------------------------------- *)

let CUMULATIVE_DAYS_SUC = Miz3_inline.prove
 (`!y. cumulative_days (SUC y) = cumulative_days y + days_in_year y`,
  ("@binding:Examples/doomsday.ml:276:4:CUMULATIVE_DAYS_SUC:0", {miz|!(y:num).
    (cumulative_days:num->num) ((SUC:num->num) (y:num)) =
    (cumulative_days:num->num) (y:num) +
    (days_in_year:num->num) (y:num) [1] by REWRITE_TAC [cumulative_days];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The main theorem: year_doomsday y = doomsday y                            *)
(*                                                                           *)
(* We prove this by strong induction on y, verifying base cases and          *)
(* showing the formula is preserved across year boundaries.                  *)
(* ------------------------------------------------------------------------- *)

(* First, prove it for years 0-399 computationally.                          *)
(* We do this by proving the formula for each year in a 400-year block       *)
(* matches the year_doomsday value.                                          *)

(* Key lemma: leap year structure within a century *)
(* For years 100*c + t where 0 < t < 100: leap_year iff 4 | t *)
let LEAP_YEAR_IN_CENTURY = Miz3_inline.prove
 (`!c t. 0 < t /\ t < 100 ==> (leap_year (100 * c + t) <=> t MOD 4 = 0)`,
  ("@binding:Examples/doomsday.ml:293:4:LEAP_YEAR_IN_CENTURY:0", {miz|!(c:num) (t:num).
    0 < (t:num) /\ (t:num) < 100
    ==> (leap_year:num->bool) (100 * (c:num) + (t:num)) =
        (t:num) MOD 4 =
        0 [1]
proof
  !(c:num) (t:num).
      (t:num) < 100
      ==> 0 < (t:num)
      ==> (leap_year:num->bool) (100 * (c:num) + (t:num)) =
          (t:num) MOD 4 =
          0 [2]
  proof
    let c t be num;
    assume (t:num) < 100 [3];
    assume 0 < (t:num) [4];
    400 MOD 4 = 0 /\ 100 MOD 4 = 0 [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),4,3;
    (num_divides:num->num->bool) 4 400 /\
    (num_divides:num->num->bool) 4 100 [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [DIVIDES_MOD]),4,3,5;
    (num_divides:num->num->bool) 400 (100 * (c:num) + (t:num))
    ==> (num_divides:num->num->bool) 4 (t:num) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (NUMBER_RULE
     (parse_term
        "f divides fh /\\ f divides h ==> fh divides h * c + t ==> f divides t"))),4,3,6;
    (100 * (c:num) + (t:num)) MOD 400 = 0 ==> (t:num) MOD 4 = 0 [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM DIVIDES_MOD]),4,3,7;
    ((t:num) MOD 4 = 0 \/ (4 * 25 * (c:num) + (t:num)) MOD 400 = 0) =
    (t:num) MOD 4 =
    0 [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [MULT_ASSOC; ARITH; TAUT (parse_term "(p \\/ q <=> p) <=> q ==> p")]),4,3,8;
    ((100 * (c:num) + (t:num)) MOD 4 = 0 \/
     (100 * (c:num) + (t:num)) MOD 400 = 0) =
    (t:num) MOD 4 =
    0 [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "100 * c = 4 * (25 * c)"); MOD_MULT_ADD]),4,3,9;
    ((100 * (c:num) + (t:num)) MOD 4 = 0 /\
     ~((100 * (c:num) + (t:num)) MOD 100 = 0) \/
     (100 * (c:num) + (t:num)) MOD 400 = 0) =
    (t:num) MOD 4 =
    0 [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [MOD_MULT_ADD; LE_1; MOD_LT]),4,3,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEAP_YEAR_MOD]),4,3,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Recurrence for year_doomsday                                              *)
(* ------------------------------------------------------------------------- *)

let YEAR_DOOMSDAY_STEP = Miz3_inline.prove
 (`!y. year_doomsday(SUC y) =
       (year_doomsday y + (if leap_year(SUC y) then 2 else 1)) MOD 7`,
  ("@binding:Examples/doomsday.ml:307:4:YEAR_DOOMSDAY_STEP:0", {miz|!(y:num).
    (year_doomsday:num->num) ((SUC:num->num) (y:num)) =
    ((year_doomsday:num->num) (y:num) +
     (if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1)) MOD
    7 [1]
proof
  let y be num;
  (leap_year:num->bool) (y:num)
  ==> (((cumulative_days:num->num) (y:num) + 366) +
       (if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1)) MOD
      7 =
      (((cumulative_days:num->num) (y:num) +
        (if (T:bool) then 2 else 1)) +
       (if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1)) MOD
      7 [2]
  proof
    assume (leap_year:num->bool) (y:num) [3];
    366 MOD 7 = 2 MOD 7 [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUM_REDUCE_CONV),3;
    ((if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1) +
     (cumulative_days:num->num) (y:num) +
     366) MOD
    7 =
    ((if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1) +
     (cumulative_days:num->num) (y:num) +
     2) MOD
    7 [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (MATCH_MP_TAC MOD_ADD_EQ_COMPAT)),3,4;
    (((cumulative_days:num->num) (y:num) + 366) +
     (if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1)) MOD
    7 =
    (((cumulative_days:num->num) (y:num) + 2) +
     (if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1)) MOD
    7 [6] by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),3,6;
  ~(leap_year:num->bool) (y:num)
  ==> (((cumulative_days:num->num) (y:num) + 365) +
       (if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1)) MOD
      7 =
      (((cumulative_days:num->num) (y:num) +
        (if (F:bool) then 2 else 1)) +
       (if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1)) MOD
      7 [7]
  proof
    assume ~(leap_year:num->bool) (y:num) [8];
    365 MOD 7 = 1 MOD 7 [9]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUM_REDUCE_CONV),8;
    ((if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1) +
     (cumulative_days:num->num) (y:num) +
     365) MOD
    7 =
    ((if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1) +
     (cumulative_days:num->num) (y:num) +
     1) MOD
    7 [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (MATCH_MP_TAC MOD_ADD_EQ_COMPAT)),8,9;
    (((cumulative_days:num->num) (y:num) + 365) +
     (if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1)) MOD
    7 =
    (((cumulative_days:num->num) (y:num) + 1) +
     (if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1)) MOD
    7 [11] by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),8,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),8,11;
  (((cumulative_days:num->num) (y:num) +
    (if (leap_year:num->bool) (y:num) then 366 else 365)) +
   (if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1)) MOD
  7 =
  (((cumulative_days:num->num) (y:num) +
    (if (leap_year:num->bool) (y:num) then 2 else 1)) +
   (if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1)) MOD
  7 [12] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,7;
  (((cumulative_days:num->num) (y:num) +
    (if (leap_year:num->bool) (y:num) then 366 else 365)) +
   (if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1)) MOD
  7 =
  (((cumulative_days:num->num) (y:num) +
    (if (leap_year:num->bool) (y:num) then 2 else 1)) MOD
   7 +
   (if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1)) MOD
  7 [13] by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC MOD_DOWN_CONV),12;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [year_doomsday; CUMULATIVE_DAYS_SUC; days_in_year]),13;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Within-century step for the doomsday formula                              *)
(* For 0 < t < 100: doomsday increments by the same leap offset              *)
(* ------------------------------------------------------------------------- *)

let DOOMSDAY_STEP = Miz3_inline.prove
 (`!c t. t < 99 ==>
         doomsday(100 * c + SUC t) =
         (doomsday(100 * c + t) + (if SUC t MOD 4 = 0 then 2 else 1)) MOD 7`,
  ("@binding:Examples/doomsday.ml:323:4:DOOMSDAY_STEP:0", {miz|!(c:num) (t:num).
    (t:num) < 99
    ==> (doomsday:num->num) (100 * (c:num) + (SUC:num->num) (t:num)) =
        ((doomsday:num->num) (100 * (c:num) + (t:num)) +
         (if (SUC:num->num) (t:num) MOD 4 = 0 then 2 else 1)) MOD
        7 [1]
proof
  let c t be num;
  assume (t:num) < 99 [2];
  (SUC:num->num) (t:num) < 100 /\ (t:num) < 100 [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),2;
  (t:num) < 100
  ==> (SUC:num->num) (t:num) < 100
  ==> ((5 * ((100 * (c:num) + (SUC:num->num) (t:num)) DIV 100) MOD 4 +
        2) MOD
       7 +
       (100 * (c:num) + (SUC:num->num) (t:num)) MOD 100 +
       ((100 * (c:num) + (SUC:num->num) (t:num)) MOD 100) DIV 4) MOD
      7 =
      (((5 * ((100 * (c:num) + (t:num)) DIV 100) MOD 4 + 2) MOD 7 +
        (100 * (c:num) + (t:num)) MOD 100 +
        ((100 * (c:num) + (t:num)) MOD 100) DIV 4) MOD
       7 +
       (if (SUC:num->num) (t:num) MOD 4 = 0 then 2 else 1)) MOD
      7 [4]
  proof
    assume (t:num) < 100 [5];
    assume (SUC:num->num) (t:num) < 100 [6];
    (SUC:num->num)
    ((5 * (c:num) MOD 4 + 2) + (t:num) + (SUC:num->num) (t:num) DIV 4) =
    ((5 * (c:num) MOD 4 + 2) + (t:num) + (t:num) DIV 4) +
    (if (SUC:num->num) (t:num) MOD 4 = 0 then 2 else 1) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),2,6,5;
    ((MOD):num->num->num)
    ((SUC:num->num)
    ((5 * (c:num) MOD 4 + 2) + (t:num) + (SUC:num->num) (t:num) DIV 4)) =
    ((MOD):num->num->num)
    (((5 * (c:num) MOD 4 + 2) + (t:num) + (t:num) DIV 4) +
     (if (SUC:num->num) (t:num) MOD 4 = 0 then 2 else 1)) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),2,6,5,7;
    (SUC:num->num)
    ((5 * (c:num) MOD 4 + 2) + (t:num) + (SUC:num->num) (t:num) DIV 4) MOD
    7 =
    (((5 * (c:num) MOD 4 + 2) + (t:num) + (t:num) DIV 4) +
     (if (SUC:num->num) (t:num) MOD 4 = 0 then 2 else 1)) MOD
    7 [9] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),2,6,5,8;
    (SUC:num->num)
    ((5 * (c:num) MOD 4 + 2) MOD 7 +
     (t:num) +
     (SUC:num->num) (t:num) DIV 4) MOD
    7 =
    (((5 * (c:num) MOD 4 + 2) MOD 7 + (t:num) + (t:num) DIV 4) MOD 7 +
     (if (SUC:num->num) (t:num) MOD 4 = 0 then 2 else 1)) MOD
    7 [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC MOD_DOWN_CONV),2,6,5,9;
    ((5 * ((100 * (c:num) + (SUC:num->num) (t:num)) DIV 100) MOD 4 + 2) MOD
     7 +
     (100 * (c:num) + (SUC:num->num) (t:num)) MOD 100 +
     ((100 * (c:num) + (SUC:num->num) (t:num)) MOD 100) DIV 4) MOD
    7 =
    (((5 * ((100 * (c:num) + (t:num)) DIV 100) MOD 4 + 2) MOD 7 +
      (100 * (c:num) + (t:num)) MOD 100 +
      ((100 * (c:num) + (t:num)) MOD 100) DIV 4) MOD
     7 +
     (if (SUC:num->num) (t:num) MOD 4 = 0 then 2 else 1)) MOD
    7 [11] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [DIV_MULT_ADD;
  MOD_MULT_ADD;
  ARITH_RULE (parse_term "~(100 = 0)");
  DIV_LT;
  MOD_LT;
  ADD_CLAUSES]),2,6,5,10;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),2,6,5,11;
  ((5 * ((100 * (c:num) + (SUC:num->num) (t:num)) DIV 100) MOD 4 + 2) MOD
   7 +
   (100 * (c:num) + (SUC:num->num) (t:num)) MOD 100 +
   ((100 * (c:num) + (SUC:num->num) (t:num)) MOD 100) DIV 4) MOD
  7 =
  (((5 * ((100 * (c:num) + (t:num)) DIV 100) MOD 4 + 2) MOD 7 +
    (100 * (c:num) + (t:num)) MOD 100 +
    ((100 * (c:num) + (t:num)) MOD 100) DIV 4) MOD
   7 +
   (if (SUC:num->num) (t:num) MOD 4 = 0 then 2 else 1)) MOD
  7 [12]
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "SUC t < 100 /\\ t < 100") STRIP_ASSUME_TAC),2,3,4;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [doomsday; century_anchor]),2,12;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Within a century: if the base case matches, the entire century matches    *)
(* ------------------------------------------------------------------------- *)

let WITHIN_CENTURY = Miz3_inline.prove
 (`!c. year_doomsday(100 * c) = doomsday(100 * c) ==>
       !t. t < 100 ==> year_doomsday(100 * c + t) = doomsday(100 * c + t)`,
  ("@binding:Examples/doomsday.ml:340:4:WITHIN_CENTURY:0", {miz|!(c:num).
    (year_doomsday:num->num) (100 * (c:num)) =
    (doomsday:num->num) (100 * (c:num))
    ==> (!(t:num).
             (t:num) < 100
             ==> (year_doomsday:num->num) (100 * (c:num) + (t:num)) =
                 (doomsday:num->num) (100 * (c:num) + (t:num))) [1]
proof
  let c be num;
  (year_doomsday:num->num) (100 * (c:num)) =
  (doomsday:num->num) (100 * (c:num))
  ==> (!(t:num).
           (t:num) < 100
           ==> (year_doomsday:num->num) (100 * (c:num) + (t:num)) =
               (doomsday:num->num) (100 * (c:num) + (t:num))) [2]
  proof
    assume (year_doomsday:num->num) (100 * (c:num)) =
           (doomsday:num->num) (100 * (c:num)) [3];
    0 < 100
    ==> (year_doomsday:num->num) (100 * (c:num)) =
        (doomsday:num->num) (100 * (c:num)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
    0 < 100
    ==> (year_doomsday:num->num) (100 * (c:num) + 0) =
        (doomsday:num->num) (100 * (c:num) + 0) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES]),3,4;
    !(t:num).
        ((t:num) < 100
         ==> (year_doomsday:num->num) (100 * (c:num) + (t:num)) =
             (doomsday:num->num) (100 * (c:num) + (t:num)))
        ==> (SUC:num->num) (t:num) < 100
        ==> (year_doomsday:num->num)
            (100 * (c:num) + (SUC:num->num) (t:num)) =
            (doomsday:num->num)
            (100 * (c:num) + (SUC:num->num) (t:num)) [6]
    proof
      let t be num;
      assume (t:num) < 100
             ==> (year_doomsday:num->num) (100 * (c:num) + (t:num)) =
                 (doomsday:num->num) (100 * (c:num) + (t:num)) [7];
      (SUC:num->num) (t:num) < 100
      ==> (year_doomsday:num->num)
          (100 * (c:num) + (SUC:num->num) (t:num)) =
          (doomsday:num->num) (100 * (c:num) + (SUC:num->num) (t:num)) [8]
      proof
        assume (SUC:num->num) (t:num) < 100 [9];
        (t:num) < 100 [10]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),3,9;
        (year_doomsday:num->num) (100 * (c:num) + (t:num)) =
        (doomsday:num->num) (100 * (c:num) + (t:num)) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),3,7,9,10;
        (year_doomsday:num->num) (100 * (c:num) + (t:num)) =
        (doomsday:num->num) (100 * (c:num) + (t:num))
        ==> (year_doomsday:num->num)
            (100 * (c:num) + (SUC:num->num) (t:num)) =
            (doomsday:num->num)
            (100 * (c:num) + (SUC:num->num) (t:num)) [12]
        proof
          assume (year_doomsday:num->num) (100 * (c:num) + (t:num)) =
                 (doomsday:num->num) (100 * (c:num) + (t:num)) [13];
          100 * (c:num) + (SUC:num->num) (t:num) =
          (SUC:num->num) (100 * (c:num) + (t:num)) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),3,7,9,13;
          (SUC:num->num) (100 * (c:num) + (t:num)) =
          100 * (c:num) + (SUC:num->num) (t:num) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),3,7,9,13;
          (t:num) < 99 [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),3,7,9,13;
          (t:num) < 99
          ==> ((doomsday:num->num) (100 * (c:num) + (t:num)) +
               (if (leap_year:num->bool)
                   (100 * (c:num) + (SUC:num->num) (t:num))
                then 2
                else 1)) MOD
              7 =
              (doomsday:num->num)
              (100 * (c:num) + (SUC:num->num) (t:num)) [17]
          proof
            assume (t:num) < 99 [18];
            0 < (SUC:num->num) (t:num) /\ (SUC:num->num) (t:num) < 100 [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,7,9,13,18;
            (leap_year:num->bool)
            (100 * (c:num) + (SUC:num->num) (t:num)) =
            (SUC:num->num) (t:num) MOD 4 =
            0
            ==> (if (leap_year:num->bool)
                    (100 * (c:num) + (SUC:num->num) (t:num))
                 then 2
                 else 1) =
                (if (SUC:num->num) (t:num) MOD 4 = 0 then 2 else 1) [20]
            proof
              assume (leap_year:num->bool)
                     (100 * (c:num) + (SUC:num->num) (t:num)) =
                     (SUC:num->num) (t:num) MOD 4 =
                     0 [21];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,7,9,13,18,21;
            (0 < (SUC:num->num) (t:num) /\ (SUC:num->num) (t:num) < 100
             ==> (leap_year:num->bool)
                 (100 * (c:num) + (SUC:num->num) (t:num)) =
                 (SUC:num->num) (t:num) MOD 4 =
                 0)
            ==> (if (leap_year:num->bool)
                    (100 * (c:num) + (SUC:num->num) (t:num))
                 then 2
                 else 1) =
                (if (SUC:num->num) (t:num) MOD 4 = 0 then 2 else 1) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),3,7,9,13,18,19,20;
            (if (leap_year:num->bool)
                (100 * (c:num) + (SUC:num->num) (t:num))
             then 2
             else 1) =
            (if (SUC:num->num) (t:num) MOD 4 = 0 then 2 else 1) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "c:num"; parse_term "SUC t"] LEAP_YEAR_IN_CENTURY)),3,7,9,13,18,22;
            (doomsday:num->num) (100 * (c:num) + (t:num)) +
            (if (leap_year:num->bool)
                (100 * (c:num) + (SUC:num->num) (t:num))
             then 2
             else 1) =
            (doomsday:num->num) (100 * (c:num) + (t:num)) +
            (if (SUC:num->num) (t:num) MOD 4 = 0 then 2 else 1) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,7,9,13,18,23;
            ((MOD):num->num->num)
            ((doomsday:num->num) (100 * (c:num) + (t:num)) +
             (if (leap_year:num->bool)
                 (100 * (c:num) + (SUC:num->num) (t:num))
              then 2
              else 1)) =
            ((MOD):num->num->num)
            ((doomsday:num->num) (100 * (c:num) + (t:num)) +
             (if (SUC:num->num) (t:num) MOD 4 = 0 then 2 else 1)) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,7,9,13,18,24;
            ((doomsday:num->num) (100 * (c:num) + (t:num)) +
             (if (leap_year:num->bool)
                 (100 * (c:num) + (SUC:num->num) (t:num))
              then 2
              else 1)) MOD
            7 =
            ((doomsday:num->num) (100 * (c:num) + (t:num)) +
             (if (SUC:num->num) (t:num) MOD 4 = 0 then 2 else 1)) MOD
            7 [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_THM_TAC),3,7,9,13,18,25;
            ((doomsday:num->num) (100 * (c:num) + (t:num)) +
             (if (leap_year:num->bool)
                 (100 * (c:num) + (SUC:num->num) (t:num))
              then 2
              else 1)) MOD
            7 =
            (doomsday:num->num)
            (100 * (c:num) + (SUC:num->num) (t:num)) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DOOMSDAY_STEP]),3,7,9,13,18,26;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),3,7,9,13,18,27;
          ((doomsday:num->num) (100 * (c:num) + (t:num)) +
           (if (leap_year:num->bool)
               (100 * (c:num) + (SUC:num->num) (t:num))
            then 2
            else 1)) MOD
          7 =
          (doomsday:num->num) (100 * (c:num) + (SUC:num->num) (t:num)) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "t < 99") ASSUME_TAC),3,7,9,13,16,17;
          ((doomsday:num->num) (100 * (c:num) + (t:num)) +
           (if (leap_year:num->bool)
               ((SUC:num->num) (100 * (c:num) + (t:num)))
            then 2
            else 1)) MOD
          7 =
          (doomsday:num->num)
          ((SUC:num->num) (100 * (c:num) + (t:num))) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "SUC(100 * c + t) = 100 * c + SUC t") SUBST1_TAC),3,7,9,13,15,28;
          (year_doomsday:num->num)
          ((SUC:num->num) (100 * (c:num) + (t:num))) =
          (doomsday:num->num)
          ((SUC:num->num) (100 * (c:num) + (t:num))) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [YEAR_DOOMSDAY_STEP]),3,7,9,13,29;
          (year_doomsday:num->num)
          (100 * (c:num) + (SUC:num->num) (t:num)) =
          (doomsday:num->num) (100 * (c:num) + (SUC:num->num) (t:num)) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "100 * c + SUC t = SUC(100 * c + t)") SUBST1_TAC),3,7,9,13,14,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),3,7,9,13,31;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "year_doomsday(100 * c + t) = doomsday(100 * c + t)")
  ASSUME_TAC),3,7,9,11,12;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),3,7,8;
  qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Century base cases: computed iteratively using the recurrence             *)
(* ------------------------------------------------------------------------- *)

let YEAR_DOOMSDAY_0 = Miz3_inline.prove
 (`year_doomsday 0 = 2`,
  ("@binding:Examples/doomsday.ml:364:4:YEAR_DOOMSDAY_0:0", {miz|(year_doomsday:num->num) 0 = 2 [1]
proof
  (0 +
   (if 0 MOD 4 = 0 /\ ~(0 MOD 100 = 0) \/ 0 MOD 400 = 0 then 2 else 1)) MOD
  7 =
  2 [2] by CONV_TAC NUM_REDUCE_CONV;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [year_doomsday; cumulative_days; LEAP_YEAR_MOD]),2;
|miz}));;

let DOOMSDAY_0 = Miz3_inline.prove
 (`doomsday 0 = 2`,
  ("@binding:Examples/doomsday.ml:369:4:DOOMSDAY_0:0", {miz|(doomsday:num->num) 0 = 2 [1]
proof
  ((5 * (0 DIV 100) MOD 4 + 2) MOD 7 + 0 MOD 100 + (0 MOD 100) DIV 4) MOD
  7 =
  2 [2] by CONV_TAC NUM_REDUCE_CONV;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [doomsday; century_anchor]),2;
|miz}));;

(* Iterative computation of year_doomsday at century boundaries *)
let compute_year_doomsday n =
  let rec go k th =
    if k >= n then th
    else
      let k_tm = mk_small_numeral k in
      let step_th = SPEC k_tm YEAR_DOOMSDAY_STEP in
      let step_th' = CONV_RULE(
        LAND_CONV(RAND_CONV NUM_SUC_CONV) THENC
        RAND_CONV(
          ONCE_DEPTH_CONV NUM_SUC_CONV THENC
          REWRITE_CONV[th; LEAP_YEAR_MOD] THENC
          NUM_REDUCE_CONV)) step_th in
      go (k+1) step_th'
  in go 0 YEAR_DOOMSDAY_0;;

let YEAR_DOOMSDAY_100 = (Miz3_inline.theorem "@binding:Examples/doomsday.ml:389:4:YEAR_DOOMSDAY_100:0" {miz|(year_doomsday:num->num) 100 = 0 [1] by ACCEPT_TAC (compute_year_doomsday 100);
|miz});;
let YEAR_DOOMSDAY_200 = (Miz3_inline.theorem "@binding:Examples/doomsday.ml:390:4:YEAR_DOOMSDAY_200:0" {miz|(year_doomsday:num->num) 200 = 5 [1] by ACCEPT_TAC (compute_year_doomsday 200);
|miz});;
let YEAR_DOOMSDAY_300 = (Miz3_inline.theorem "@binding:Examples/doomsday.ml:391:4:YEAR_DOOMSDAY_300:0" {miz|(year_doomsday:num->num) 300 = 3 [1] by ACCEPT_TAC (compute_year_doomsday 300);
|miz});;
let YEAR_DOOMSDAY_400 = (Miz3_inline.theorem "@binding:Examples/doomsday.ml:392:4:YEAR_DOOMSDAY_400:0" {miz|(year_doomsday:num->num) 400 = 2 [1] by ACCEPT_TAC (compute_year_doomsday 400);
|miz});;

(* Doomsday algorithm values at century boundaries *)
let DOOMSDAY_100 = Miz3_inline.prove(`doomsday 100 = 0`,
  ("@binding:Examples/doomsday.ml:395:4:DOOMSDAY_100:0", {miz|(doomsday:num->num) 100 = 0 [1]
proof
  ((5 * (100 DIV 100) MOD 4 + 2) MOD 7 +
   100 MOD 100 +
   (100 MOD 100) DIV 4) MOD
  7 =
  0 [2] by CONV_TAC NUM_REDUCE_CONV;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [doomsday; century_anchor]),2;
|miz}));;
let DOOMSDAY_200 = Miz3_inline.prove(`doomsday 200 = 5`,
  ("@binding:Examples/doomsday.ml:397:4:DOOMSDAY_200:0", {miz|(doomsday:num->num) 200 = 5 [1]
proof
  ((5 * (200 DIV 100) MOD 4 + 2) MOD 7 +
   200 MOD 100 +
   (200 MOD 100) DIV 4) MOD
  7 =
  5 [2] by CONV_TAC NUM_REDUCE_CONV;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [doomsday; century_anchor]),2;
|miz}));;
let DOOMSDAY_300 = Miz3_inline.prove(`doomsday 300 = 3`,
  ("@binding:Examples/doomsday.ml:399:4:DOOMSDAY_300:0", {miz|(doomsday:num->num) 300 = 3 [1]
proof
  ((5 * (300 DIV 100) MOD 4 + 2) MOD 7 +
   300 MOD 100 +
   (300 MOD 100) DIV 4) MOD
  7 =
  3 [2] by CONV_TAC NUM_REDUCE_CONV;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [doomsday; century_anchor]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* 400-year periodicity for both doomsday and year_doomsday                  *)
(* ------------------------------------------------------------------------- *)

let LEAP_YEAR_400_PERIOD = Miz3_inline.prove
 (`!y. leap_year(y + 400) <=> leap_year y`,
  ("@binding:Examples/doomsday.ml:406:4:LEAP_YEAR_400_PERIOD:0", {miz|!(y:num).
    (leap_year:num->bool) ((y:num) + 400) =
    (leap_year:num->bool) (y:num) [1]
proof
  let y be num;
  ((y:num) MOD 4 = 0 /\ ~((y:num) MOD 100 = 0) \/
   ((y:num) + 4 * 100) MOD 400 = 0) =
  ((y:num) MOD 4 = 0 /\ ~((y:num) MOD 100 = 0) \/ (y:num) MOD 400 = 0) [2]
    by REWRITE_TAC [ARITH_RULE (parse_term "4 * 100 = 400 * 1"); MOD_MULT_ADD];
  (((y:num) + 400) MOD 4 = 0 /\ ~(((y:num) + 400) MOD 100 = 0) \/
   ((y:num) + 400) MOD 400 = 0) =
  ((y:num) MOD 4 = 0 /\ ~((y:num) MOD 100 = 0) \/ (y:num) MOD 400 = 0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "y + 400 = y + 4 * 100"); MOD_MULT_ADD]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEAP_YEAR_MOD]),3;
|miz}));;

let DOOMSDAY_400_PERIOD = Miz3_inline.prove
 (`!y. doomsday(y + 400) = doomsday y`,
  ("@binding:Examples/doomsday.ml:412:4:DOOMSDAY_400_PERIOD:0", {miz|!(y:num).
    (doomsday:num->num) ((y:num) + 400) = (doomsday:num->num) (y:num) [1]
proof
  let y be num;
  ((5 * (4 + (y:num) DIV 100) MOD 4 + 2) MOD 7 +
   (y:num) MOD 100 +
   ((y:num) MOD 100) DIV 4) MOD
  7 =
  ((5 * ((y:num) DIV 100) MOD 4 + 2) MOD 7 +
   (y:num) MOD 100 +
   ((y:num) MOD 100) DIV 4) MOD
  7 [2]
    by REWRITE_TAC [ARITH_RULE (parse_term "4 + y = 4 * 1 + y"); MOD_MULT_ADD];
  ((5 * ((100 * 4 + (y:num)) DIV 100) MOD 4 + 2) MOD 7 +
   (y:num) MOD 100 +
   ((y:num) MOD 100) DIV 4) MOD
  7 =
  ((5 * ((y:num) DIV 100) MOD 4 + 2) MOD 7 +
   (y:num) MOD 100 +
   ((y:num) MOD 100) DIV 4) MOD
  7 [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [DIV_MULT_ADD; ARITH_RULE (parse_term "~(100 = 0)")]),2;
  ((5 * (((y:num) + 400) DIV 100) MOD 4 + 2) MOD 7 +
   ((y:num) + 400) MOD 100 +
   (((y:num) + 400) MOD 100) DIV 4) MOD
  7 =
  ((5 * ((y:num) DIV 100) MOD 4 + 2) MOD 7 +
   (y:num) MOD 100 +
   ((y:num) MOD 100) DIV 4) MOD
  7 [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "y + 400 = 100 * 4 + y"); MOD_MULT_ADD]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [doomsday; century_anchor]),4;
|miz}));;

let YEAR_DOOMSDAY_400_PERIOD = Miz3_inline.prove
 (`!y. year_doomsday(y + 400) = year_doomsday y`,
  ("@binding:Examples/doomsday.ml:419:4:YEAR_DOOMSDAY_400_PERIOD:0", {miz|!(y:num).
    (year_doomsday:num->num) ((y:num) + 400) =
    (year_doomsday:num->num) (y:num) [1]
proof
  (year_doomsday:num->num) (0 + 400) = (year_doomsday:num->num) 0 [2]
    by REWRITE_TAC [ADD_CLAUSES; YEAR_DOOMSDAY_400; YEAR_DOOMSDAY_0];
  !(y:num).
      (year_doomsday:num->num) ((y:num) + 400) =
      (year_doomsday:num->num) (y:num)
      ==> (year_doomsday:num->num) ((SUC:num->num) (y:num) + 400) =
          (year_doomsday:num->num) ((SUC:num->num) (y:num)) [3]
  proof
    let y be num;
    assume (year_doomsday:num->num) ((y:num) + 400) =
           (year_doomsday:num->num) (y:num) [4];
    (leap_year:num->bool) ((SUC:num->num) (y:num) + 400) =
    (leap_year:num->bool) ((SUC:num->num) (y:num)) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEAP_YEAR_400_PERIOD]),4;
    (leap_year:num->bool) ((SUC:num->num) ((y:num) + 400)) =
    (leap_year:num->bool) ((SUC:num->num) (y:num)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "SUC(y + 400) = SUC y + 400")]),4,5;
    ((year_doomsday:num->num) ((y:num) + 400) +
     (if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1)) MOD
    7 =
    ((year_doomsday:num->num) (y:num) +
     (if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1)) MOD
    7 [7] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    ((year_doomsday:num->num) ((y:num) + 400) +
     (if (leap_year:num->bool) ((SUC:num->num) ((y:num) + 400))
      then 2
      else 1)) MOD
    7 =
    ((year_doomsday:num->num) (y:num) +
     (if (leap_year:num->bool) ((SUC:num->num) (y:num)) then 2 else 1)) MOD
    7 [8] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "leap_year(SUC(y + 400)) <=> leap_year(SUC y)")
  SUBST1_TAC),4,6,7;
    (year_doomsday:num->num) ((SUC:num->num) ((y:num) + 400)) =
    (year_doomsday:num->num) ((SUC:num->num) (y:num)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [YEAR_DOOMSDAY_STEP]),4,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "SUC y + 400 = SUC(y + 400)")]),4,9;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Century base case for all c: year_doomsday(100*c) = doomsday(100*c)       *)
(* ------------------------------------------------------------------------- *)

let CENTURY_BASE_ALL = Miz3_inline.prove
 (`!c. year_doomsday(100 * c) = doomsday(100 * c)`,
  ("@binding:Examples/doomsday.ml:434:4:CENTURY_BASE_ALL:0", {miz|!(c:num).
    (year_doomsday:num->num) (100 * (c:num)) =
    (doomsday:num->num) (100 * (c:num)) [1]
proof
  let c be num;
  ~(4 = 0) [2] by ARITH_TAC;
  !(q:num).
      (c:num) DIV 4 = (q:num)
      ==> (c:num) = (q:num) * 4 + (c:num) MOD 4 /\ (c:num) MOD 4 < 4
      ==> (year_doomsday:num->num) (100 * (c:num)) =
          (doomsday:num->num) (100 * (c:num)) [3]
  proof
    let q be num;
    assume (c:num) DIV 4 = (q:num) [4];
    !(r:num).
        (c:num) MOD 4 = (r:num)
        ==> (c:num) = (q:num) * 4 + (r:num) /\ (r:num) < 4
        ==> (year_doomsday:num->num) (100 * (c:num)) =
            (doomsday:num->num) (100 * (c:num)) [5]
    proof
      let r be num;
      assume (c:num) MOD 4 = (r:num) [6];
      (r:num) < 4
      ==> (c:num) = (q:num) * 4 + (r:num)
      ==> (year_doomsday:num->num) (100 * (c:num)) =
          (doomsday:num->num) (100 * (c:num)) [7]
      proof
        assume (r:num) < 4 [8];
        assume (c:num) = (q:num) * 4 + (r:num) [9];
        100 * ((q:num) * 4 + (r:num)) = 400 * (q:num) + 100 * (r:num) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),4,6,9,8;
        100 * (c:num) = 400 * (q:num) + 100 * (r:num) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,9,8,10;
        (year_doomsday:num->num) 0 = (doomsday:num->num) 0 /\
        (year_doomsday:num->num) 100 = (doomsday:num->num) 100 /\
        (year_doomsday:num->num) 200 = (doomsday:num->num) 200 /\
        (year_doomsday:num->num) 300 = (doomsday:num->num) 300 [12] by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC
  [YEAR_DOOMSDAY_0;
  YEAR_DOOMSDAY_100;
  YEAR_DOOMSDAY_200;
  YEAR_DOOMSDAY_300;
  DOOMSDAY_0;
  DOOMSDAY_100;
  DOOMSDAY_200;
  DOOMSDAY_300]),4,6,9,8;
        (year_doomsday:num->num) (100 * 0) =
        (doomsday:num->num) (100 * 0) /\
        (year_doomsday:num->num) (100 * 1) =
        (doomsday:num->num) (100 * 1) /\
        (year_doomsday:num->num) (100 * 2) =
        (doomsday:num->num) (100 * 2) /\
        (year_doomsday:num->num) (100 * 3) =
        (doomsday:num->num) (100 * 3) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),4,6,9,8,12;
        !(r:num).
            (r:num) < 4
            ==> (year_doomsday:num->num) (100 * (r:num)) =
                (doomsday:num->num) (100 * (r:num)) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC EXPAND_CASES_CONV),4,6,9,8,13;
        !(r:num).
            (r:num) < 4
            ==> (year_doomsday:num->num) (400 * 0 + 100 * (r:num)) =
                (doomsday:num->num) (400 * 0 + 100 * (r:num)) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES]),4,6,9,8,14;
        !(q':num).
            (!(r:num).
                 (r:num) < 4
                 ==> (year_doomsday:num->num)
                     (400 * (q':num) + 100 * (r:num)) =
                     (doomsday:num->num)
                     (400 * (q':num) + 100 * (r:num)))
            ==> (!(r:num).
                     (r:num) < 4
                     ==> (year_doomsday:num->num)
                         (400 * (SUC:num->num) (q':num) +
                          100 * (r:num)) =
                         (doomsday:num->num)
                         (400 * (SUC:num->num) (q':num) +
                          100 * (r:num))) [16]
        proof
          let q' be num;
          assume !(r:num).
                     (r:num) < 4
                     ==> (year_doomsday:num->num)
                         (400 * (q':num) + 100 * (r:num)) =
                         (doomsday:num->num)
                         (400 * (q':num) + 100 * (r:num)) [17];
          !(r':num).
              (r':num) < 4
              ==> (year_doomsday:num->num)
                  (400 * (SUC:num->num) (q':num) + 100 * (r':num)) =
                  (doomsday:num->num)
                  (400 * (SUC:num->num) (q':num) + 100 * (r':num)) [18]
          proof
            let r' be num;
            assume (r':num) < 4 [19];
            (year_doomsday:num->num) (400 * (q':num) + 100 * (r':num)) =
            (doomsday:num->num) (400 * (q':num) + 100 * (r':num)) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,6,9,8,17,19,19;
            (year_doomsday:num->num)
            ((400 * (q':num) + 100 * (r':num)) + 400) =
            (doomsday:num->num)
            ((400 * (q':num) + 100 * (r':num)) + 400) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [YEAR_DOOMSDAY_400_PERIOD; DOOMSDAY_400_PERIOD]),4,6,9,8,17,19,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "400 * SUC q + x = (400 * q + x) + 400")]),4,6,9,8,17,19,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),4,6,9,8,17,18;
        !(q:num) (r:num).
            (r:num) < 4
            ==> (year_doomsday:num->num)
                (400 * (q:num) + 100 * (r:num)) =
                (doomsday:num->num) (400 * (q:num) + 100 * (r:num)) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (INDUCT_TAC),4,6,9,8,15,16;
        !(r:num).
            (r:num) < 4
            ==> (year_doomsday:num->num)
                (400 * (q:num) + 100 * (r:num)) =
                (doomsday:num->num) (400 * (q:num) + 100 * (r:num)) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "q:num"), (parse_term "q:num"))),4,6,9,8,22;
        (r:num) < 4
        ==> (year_doomsday:num->num) (400 * (q:num) + 100 * (r:num)) =
            (doomsday:num->num) (400 * (q:num) + 100 * (r:num)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "r:num"), (parse_term "r:num"))),4,6,9,8,23;
        (year_doomsday:num->num) (400 * (q:num) + 100 * (r:num)) =
        (doomsday:num->num) (400 * (q:num) + 100 * (r:num)) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "r < 4") MP_TAC),4,6,9,8,8,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "100 * c = 400 * q + 100 * r") SUBST1_TAC),4,6,9,8,11,25;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,6,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC (parse_term "r = c MOD 4")),4,5;
  (c:num) = (c:num) DIV 4 * 4 + (c:num) MOD 4 /\ (c:num) MOD 4 < 4
  ==> (year_doomsday:num->num) (100 * (c:num)) =
      (doomsday:num->num) (100 * (c:num)) [26]
    by MIZ3_HOL_BRANCHES [] 1 (ABBREV_TAC (parse_term "q = c DIV 4")),3;
  (~(4 = 0)
   ==> (c:num) = (c:num) DIV 4 * 4 + (c:num) MOD 4 /\ (c:num) MOD 4 < 4)
  ==> (year_doomsday:num->num) (100 * (c:num)) =
      (doomsday:num->num) (100 * (c:num)) [27]
    by MIZ3_HOL_BRANCHES [] 2 (ANTS_TAC),2,26;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "c:num"; parse_term "4"] DIVISION)),27;
|miz}));;

(* ========================================================================= *)
(* THE MAIN THEOREM: year_doomsday y = doomsday y for all y                  *)
(* ========================================================================= *)

let YEAR_DOOMSDAY_EQ_DOOMSDAY = Miz3_inline.prove
 (`!y. year_doomsday y = doomsday y`,
  ("@binding:Examples/doomsday.ml:460:4:YEAR_DOOMSDAY_EQ_DOOMSDAY:0", {miz|!(y:num).
    (year_doomsday:num->num) (y:num) = (doomsday:num->num) (y:num) [1]
proof
  let y be num;
  ~(100 = 0) [2] by ARITH_TAC;
  !(c:num).
      (y:num) DIV 100 = (c:num)
      ==> (y:num) = (c:num) * 100 + (y:num) MOD 100 /\
          (y:num) MOD 100 < 100
      ==> (year_doomsday:num->num) (y:num) =
          (doomsday:num->num) (y:num) [3]
  proof
    let c be num;
    assume (y:num) DIV 100 = (c:num) [4];
    !(t:num).
        (y:num) MOD 100 = (t:num)
        ==> (y:num) = (c:num) * 100 + (t:num) /\ (t:num) < 100
        ==> (year_doomsday:num->num) (y:num) =
            (doomsday:num->num) (y:num) [5]
    proof
      let t be num;
      assume (y:num) MOD 100 = (t:num) [6];
      (t:num) < 100
      ==> (y:num) = (c:num) * 100 + (t:num)
      ==> (year_doomsday:num->num) (y:num) =
          (doomsday:num->num) (y:num) [7]
      proof
        assume (t:num) < 100 [8];
        assume (y:num) = (c:num) * 100 + (t:num) [9];
        (y:num) = 100 * (c:num) + (t:num) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),4,6,9,8;
        ((t:num) < 100
         ==> (year_doomsday:num->num) (100 * (c:num) + (t:num)) =
             (doomsday:num->num) (100 * (c:num) + (t:num)))
        ==> (year_doomsday:num->num) (100 * (c:num) + (t:num)) =
            (doomsday:num->num) (100 * (c:num) + (t:num)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,6,9,8;
        (!(t:num).
             (t:num) < 100
             ==> (year_doomsday:num->num) (100 * (c:num) + (t:num)) =
                 (doomsday:num->num) (100 * (c:num) + (t:num)))
        ==> (year_doomsday:num->num) (100 * (c:num) + (t:num)) =
            (doomsday:num->num) (100 * (c:num) + (t:num)) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "t:num")))),4,6,9,8,11;
        ((year_doomsday:num->num) (100 * (c:num)) =
         (doomsday:num->num) (100 * (c:num))
         ==> (!(t:num).
                  (t:num) < 100
                  ==> (year_doomsday:num->num)
                      (100 * (c:num) + (t:num)) =
                      (doomsday:num->num) (100 * (c:num) + (t:num))))
        ==> (year_doomsday:num->num) (100 * (c:num) + (t:num)) =
            (doomsday:num->num) (100 * (c:num) + (t:num)) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (fun th -> MP_TAC (MP th (SPEC (parse_term "c:num") CENTURY_BASE_ALL)))),4,6,9,8,12;
        (year_doomsday:num->num) (100 * (c:num) + (t:num)) =
        (doomsday:num->num) (100 * (c:num) + (t:num)) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "c:num") WITHIN_CENTURY)),4,6,9,8,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "y = 100 * c + t") SUBST1_TAC),4,6,9,8,10,14;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,6,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC (parse_term "t = y MOD 100")),4,5;
  (y:num) = (y:num) DIV 100 * 100 + (y:num) MOD 100 /\
  (y:num) MOD 100 < 100
  ==> (year_doomsday:num->num) (y:num) = (doomsday:num->num) (y:num) [15]
    by MIZ3_HOL_BRANCHES [] 1 (ABBREV_TAC (parse_term "c = y DIV 100")),3;
  (~(100 = 0)
   ==> (y:num) = (y:num) DIV 100 * 100 + (y:num) MOD 100 /\
       (y:num) MOD 100 < 100)
  ==> (year_doomsday:num->num) (y:num) = (doomsday:num->num) (y:num) [16]
    by MIZ3_HOL_BRANCHES [] 2 (ANTS_TAC),2,15;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "y:num"; parse_term "100"] DIVISION)),16;
|miz}));;

(* ========================================================================= *)
(* DOOMSDAY_CORRECT: The Doomsday algorithm gives the correct day of week    *)
(* for the doomsday date in every month of every year.                       *)
(* ========================================================================= *)

let DOOMSDAY_CORRECT = Miz3_inline.prove
 (`!y m. 1 <= m /\ m <= 12 ==>
         day_of_week y m (doomsday_date y m) = doomsday y`,
  ("@binding:Examples/doomsday.ml:478:4:DOOMSDAY_CORRECT:0", {miz|!(y:num) (m:num).
    1 <= (m:num) /\ (m:num) <= 12
    ==> (day_of_week:num->num->num->num) (y:num) (m:num)
        ((doomsday_date:num->num->num) (y:num) (m:num)) =
        (doomsday:num->num) (y:num) [1]
proof
  !(m:num) (y:num).
      (m:num) <= 12
      ==> 1 <= (m:num)
      ==> (day_of_week:num->num->num->num) (y:num) (m:num)
          ((doomsday_date:num->num->num) (y:num) (m:num)) =
          (doomsday:num->num) (y:num) [2]
  proof
    let m y be num;
    assume (m:num) <= 12 [3];
    assume 1 <= (m:num) [4];
    (1 <= (m:num) /\ (m:num) <= 12
     ==> (day_of_week:num->num->num->num) (y:num) (m:num)
         ((doomsday_date:num->num->num) (y:num) (m:num)) =
         (year_doomsday:num->num) (y:num))
    ==> (day_of_week:num->num->num->num) (y:num) (m:num)
        ((doomsday_date:num->num->num) (y:num) (m:num)) =
        (doomsday:num->num) (y:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [YEAR_DOOMSDAY_EQ_DOOMSDAY]),4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "y:num"; parse_term "m:num"] YEAR_DOOMSDAY_EQ_DOW)),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ========================================================================= *)
(* Part 6: Corollaries and applications                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Day-of-week shift: adding days shifts the weekday                         *)
(* ------------------------------------------------------------------------- *)

let DOW_SHIFT = Miz3_inline.prove
 (`!y m d1 d2. day_of_week y m (d1 + d2) = (day_of_week y m d1 + d2) MOD 7`,
  ("@binding:Examples/doomsday.ml:493:4:DOW_SHIFT:0", {miz|!(y:num) (m:num) (d1:num) (d2:num).
    (day_of_week:num->num->num->num) (y:num) (m:num)
    ((d1:num) + (d2:num)) =
    ((day_of_week:num->num->num->num) (y:num) (m:num) (d1:num) +
     (d2:num)) MOD
    7 [1]
proof
  let y m d1 d2 be num;
  ((cumulative_days:num->num) (y:num) +
   (cumdays_before:num->num->num) (y:num) (m:num) +
   (d1:num) +
   (d2:num)) +
  5 =
  (((cumulative_days:num->num) (y:num) +
    (cumdays_before:num->num->num) (y:num) (m:num) +
    (d1:num)) +
   5) +
  (d2:num) [2] by ARITH_TAC;
  ((MOD):num->num->num)
  (((cumulative_days:num->num) (y:num) +
    (cumdays_before:num->num->num) (y:num) (m:num) +
    (d1:num) +
    (d2:num)) +
   5) =
  ((MOD):num->num->num)
  ((((cumulative_days:num->num) (y:num) +
     (cumdays_before:num->num->num) (y:num) (m:num) +
     (d1:num)) +
    5) +
   (d2:num)) [3] by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),2;
  (((cumulative_days:num->num) (y:num) +
    (cumdays_before:num->num->num) (y:num) (m:num) +
    (d1:num) +
    (d2:num)) +
   5) MOD
  7 =
  ((((cumulative_days:num->num) (y:num) +
     (cumdays_before:num->num->num) (y:num) (m:num) +
     (d1:num)) +
    5) +
   (d2:num)) MOD
  7 [4] by MIZ3_HOL_BRANCHES [] 1 (AP_THM_TAC),3;
  (((cumulative_days:num->num) (y:num) +
    (cumdays_before:num->num->num) (y:num) (m:num) +
    (d1:num) +
    (d2:num)) +
   5) MOD
  7 =
  ((((cumulative_days:num->num) (y:num) +
     (cumdays_before:num->num->num) (y:num) (m:num) +
     (d1:num)) +
    5) MOD
   7 +
   (d2:num)) MOD
  7 [5] by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC MOD_DOWN_CONV),4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [day_of_week; day_number; day_of_year]),5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Day-of-week from doomsday: for any date on or after the doomsday date     *)
(* ------------------------------------------------------------------------- *)

let DOW_FROM_DOOMSDAY = Miz3_inline.prove
 (`!y m d. 1 <= m /\ m <= 12 /\ doomsday_date y m <= d ==>
           day_of_week y m d = (doomsday y + d - doomsday_date y m) MOD 7`,
  ("@binding:Examples/doomsday.ml:504:4:DOW_FROM_DOOMSDAY:0", {miz|!(y:num) (m:num) (d:num).
    1 <= (m:num) /\
    (m:num) <= 12 /\
    (doomsday_date:num->num->num) (y:num) (m:num) <= (d:num)
    ==> (day_of_week:num->num->num->num) (y:num) (m:num) (d:num) =
        ((doomsday:num->num) (y:num) +
         (d:num) - (doomsday_date:num->num->num) (y:num) (m:num)) MOD
        7 [1]
proof
  !(d:num) (y:num) (m:num).
      (doomsday_date:num->num->num) (y:num) (m:num) <= (d:num)
      ==> (m:num) <= 12
      ==> 1 <= (m:num)
      ==> (day_of_week:num->num->num->num) (y:num) (m:num) (d:num) =
          ((doomsday:num->num) (y:num) +
           (d:num) - (doomsday_date:num->num->num) (y:num) (m:num)) MOD
          7 [2]
  proof
    let d y m be num;
    assume (doomsday_date:num->num->num) (y:num) (m:num) <= (d:num) [3];
    assume (m:num) <= 12 [4];
    assume 1 <= (m:num) [5];
    (d:num) =
    (doomsday_date:num->num->num) (y:num) (m:num) +
    (d:num) - (doomsday_date:num->num->num) (y:num) (m:num) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),5,4,3;
    (doomsday:num->num) (y:num) +
    (d:num) - (doomsday_date:num->num->num) (y:num) (m:num) =
    (doomsday:num->num) (y:num) +
    ((doomsday_date:num->num->num) (y:num) (m:num) +
     (d:num) - (doomsday_date:num->num->num) (y:num) (m:num)) -
    (doomsday_date:num->num->num) (y:num) (m:num) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),5,4,3;
    ((MOD):num->num->num)
    ((doomsday:num->num) (y:num) +
     (d:num) - (doomsday_date:num->num->num) (y:num) (m:num)) =
    ((MOD):num->num->num)
    ((doomsday:num->num) (y:num) +
     ((doomsday_date:num->num->num) (y:num) (m:num) +
      (d:num) - (doomsday_date:num->num->num) (y:num) (m:num)) -
     (doomsday_date:num->num->num) (y:num) (m:num)) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),5,4,3,7;
    ((doomsday:num->num) (y:num) +
     (d:num) - (doomsday_date:num->num->num) (y:num) (m:num)) MOD
    7 =
    ((doomsday:num->num) (y:num) +
     ((doomsday_date:num->num->num) (y:num) (m:num) +
      (d:num) - (doomsday_date:num->num->num) (y:num) (m:num)) -
     (doomsday_date:num->num->num) (y:num) (m:num)) MOD
    7 [9] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),5,4,3,8;
    ((day_of_week:num->num->num->num) (y:num) (m:num)
     ((doomsday_date:num->num->num) (y:num) (m:num)) +
     (d:num) - (doomsday_date:num->num->num) (y:num) (m:num)) MOD
    7 =
    ((doomsday:num->num) (y:num) +
     ((doomsday_date:num->num->num) (y:num) (m:num) +
      (d:num) - (doomsday_date:num->num->num) (y:num) (m:num)) -
     (doomsday_date:num->num->num) (y:num) (m:num)) MOD
    7 [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [DOOMSDAY_CORRECT]),5,4,3,9;
    (day_of_week:num->num->num->num) (y:num) (m:num)
    ((doomsday_date:num->num->num) (y:num) (m:num) +
     (d:num) - (doomsday_date:num->num->num) (y:num) (m:num)) =
    ((doomsday:num->num) (y:num) +
     ((doomsday_date:num->num->num) (y:num) (m:num) +
      (d:num) - (doomsday_date:num->num->num) (y:num) (m:num)) -
     (doomsday_date:num->num->num) (y:num) (m:num)) MOD
    7 [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [DOW_SHIFT]),5,4,3,10;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "d = doomsday_date y m + (d - doomsday_date y m)")
  SUBST1_TAC),5,4,3,6,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cumulative days 400-year periodicity (mod 7)                              *)
(* ------------------------------------------------------------------------- *)

let compute_cumdays n =
  let rec go k th =
    if k >= n then th
    else
      let k_tm = mk_small_numeral k in
      let step_th = SPEC k_tm CUMULATIVE_DAYS_SUC in
      let step_th' = CONV_RULE(
        LAND_CONV(RAND_CONV NUM_SUC_CONV) THENC
        RAND_CONV(
          ONCE_DEPTH_CONV NUM_SUC_CONV THENC
          REWRITE_CONV[th; days_in_year; LEAP_YEAR_MOD] THENC
          NUM_REDUCE_CONV)) step_th in
      go (k+1) step_th'
  in go 0 (CONJUNCT1 cumulative_days);;

let CUMDAYS_400 = (Miz3_inline.theorem "@binding:Examples/doomsday.ml:534:4:CUMDAYS_400:0" {miz|(cumulative_days:num->num) 400 = 146097 [1] by ACCEPT_TAC (compute_cumdays 400);
|miz});;

let CUMULATIVE_DAYS_400_MOD7 = Miz3_inline.prove
 (`!y. cumulative_days(y + 400) MOD 7 = cumulative_days y MOD 7`,
  ("@binding:Examples/doomsday.ml:536:4:CUMULATIVE_DAYS_400_MOD7:0", {miz|!(y:num).
    (cumulative_days:num->num) ((y:num) + 400) MOD 7 =
    (cumulative_days:num->num) (y:num) MOD 7 [1]
proof
  146097 MOD 7 = 0 MOD 7 [2] by CONV_TAC NUM_REDUCE_CONV;
  (cumulative_days:num->num) (0 + 400) MOD 7 =
  (cumulative_days:num->num) 0 MOD 7 [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ADD_CLAUSES; CUMDAYS_400; cumulative_days]),2;
  !(y:num).
      (cumulative_days:num->num) ((y:num) + 400) MOD 7 =
      (cumulative_days:num->num) (y:num) MOD 7
      ==> (cumulative_days:num->num) ((SUC:num->num) (y:num) + 400) MOD
          7 =
          (cumulative_days:num->num) ((SUC:num->num) (y:num)) MOD 7 [4]
  proof
    let y be num;
    assume (cumulative_days:num->num) ((y:num) + 400) MOD 7 =
           (cumulative_days:num->num) (y:num) MOD 7 [5];
    (leap_year:num->bool) ((y:num) + 400) =
    (leap_year:num->bool) (y:num) [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEAP_YEAR_400_PERIOD]),5;
    (leap_year:num->bool) (y:num)
    ==> ((cumulative_days:num->num) ((y:num) + 400) + 366) MOD 7 =
        ((cumulative_days:num->num) (y:num) + 366) MOD 7 [7]
    proof
      assume (leap_year:num->bool) (y:num) [8];
      (366 + (cumulative_days:num->num) ((y:num) + 400)) MOD 7 =
      (366 + (cumulative_days:num->num) (y:num)) MOD 7 [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MOD_ADD_EQ_COMPAT),5,8,5;
      ((cumulative_days:num->num) ((y:num) + 400) + 366) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 366) MOD 7 [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),5,8,9;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),5,8,10;
    ~(leap_year:num->bool) (y:num)
    ==> ((cumulative_days:num->num) ((y:num) + 400) + 365) MOD 7 =
        ((cumulative_days:num->num) (y:num) + 365) MOD 7 [11]
    proof
      assume ~(leap_year:num->bool) (y:num) [12];
      (365 + (cumulative_days:num->num) ((y:num) + 400)) MOD 7 =
      (365 + (cumulative_days:num->num) (y:num)) MOD 7 [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MOD_ADD_EQ_COMPAT),5,12,5;
      ((cumulative_days:num->num) ((y:num) + 400) + 365) MOD 7 =
      ((cumulative_days:num->num) (y:num) + 365) MOD 7 [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),5,12,13;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),5,12,14;
    ((cumulative_days:num->num) ((y:num) + 400) +
     (if (leap_year:num->bool) (y:num) then 366 else 365)) MOD
    7 =
    ((cumulative_days:num->num) (y:num) +
     (if (leap_year:num->bool) (y:num) then 366 else 365)) MOD
    7 [15] by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),5,7,11;
    ((cumulative_days:num->num) ((y:num) + 400) +
     (if (leap_year:num->bool) ((y:num) + 400) then 366 else 365)) MOD
    7 =
    ((cumulative_days:num->num) (y:num) +
     (if (leap_year:num->bool) (y:num) then 366 else 365)) MOD
    7 [16] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "leap_year(y + 400) <=> leap_year y")
  (fun th -> REWRITE_TAC [th])),5,6,15;
    (cumulative_days:num->num) ((SUC:num->num) ((y:num) + 400)) MOD 7 =
    (cumulative_days:num->num) ((SUC:num->num) (y:num)) MOD 7 [17]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CUMULATIVE_DAYS_SUC; days_in_year]),5,16;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "SUC y + 400 = SUC(y + 400)")]),5,17;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* 400-year periodicity for the full day_of_week function                    *)
(* ------------------------------------------------------------------------- *)

let DAY_OF_WEEK_400_PERIOD = Miz3_inline.prove
 (`!y m d. day_of_week (y + 400) m d = day_of_week y m d`,
  ("@binding:Examples/doomsday.ml:556:4:DAY_OF_WEEK_400_PERIOD:0", {miz|!(y:num) (m:num) (d:num).
    (day_of_week:num->num->num->num) ((y:num) + 400) (m:num) (d:num) =
    (day_of_week:num->num->num->num) (y:num) (m:num) (d:num) [1]
proof
  let y m d be num;
  (cumdays_before:num->num->num) ((y:num) + 400) (m:num) =
  (cumdays_before:num->num->num) (y:num) (m:num) [2]
    by REWRITE_TAC [cumdays_before; LEAP_YEAR_400_PERIOD];
  (cumulative_days:num->num) ((y:num) + 400) MOD 7 =
  (cumulative_days:num->num) (y:num) MOD 7 [3]
    by REWRITE_TAC [CUMULATIVE_DAYS_400_MOD7];
  (((cumdays_before:num->num->num) (y:num) (m:num) + (d:num)) +
   (cumulative_days:num->num) ((y:num) + 400)) MOD
  7 =
  (((cumdays_before:num->num->num) (y:num) (m:num) + (d:num)) +
   (cumulative_days:num->num) (y:num)) MOD
  7 [4] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MOD_ADD_EQ_COMPAT),3;
  ((cumulative_days:num->num) ((y:num) + 400) +
   (cumdays_before:num->num->num) (y:num) (m:num) +
   (d:num)) MOD
  7 =
  ((cumulative_days:num->num) (y:num) +
   (cumdays_before:num->num->num) (y:num) (m:num) +
   (d:num)) MOD
  7 [5] by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ADD_SYM]),4;
  (5 +
   (cumulative_days:num->num) ((y:num) + 400) +
   (cumdays_before:num->num->num) (y:num) (m:num) +
   (d:num)) MOD
  7 =
  (5 +
   (cumulative_days:num->num) (y:num) +
   (cumdays_before:num->num->num) (y:num) (m:num) +
   (d:num)) MOD
  7 [6] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MOD_ADD_EQ_COMPAT),5;
  (((cumulative_days:num->num) ((y:num) + 400) +
    (cumdays_before:num->num->num) (y:num) (m:num) +
    (d:num)) +
   5) MOD
  7 =
  (((cumulative_days:num->num) (y:num) +
    (cumdays_before:num->num->num) (y:num) (m:num) +
    (d:num)) +
   5) MOD
  7 [7] by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ADD_SYM]),6;
  (((cumulative_days:num->num) ((y:num) + 400) +
    (cumdays_before:num->num->num) ((y:num) + 400) (m:num) +
    (d:num)) +
   5) MOD
  7 =
  (((cumulative_days:num->num) (y:num) +
    (cumdays_before:num->num->num) (y:num) (m:num) +
    (d:num)) +
   5) MOD
  7 [8] by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "cumdays_before (y + 400) m = cumdays_before y m")
  SUBST1_TAC),2,7;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [day_of_week; day_number; day_of_year]),8;
|miz}));;

(* ========================================================================= *)
(* Part 7: Full doomsday algorithm for any date                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Day-of-week is periodic with period 7 in the day argument                 *)
(* ------------------------------------------------------------------------- *)

let DOW_PERIOD = Miz3_inline.prove
 (`!y m d k. day_of_week y m (d + 7 * k) = day_of_week y m d`,
  ("@binding:Examples/doomsday.ml:578:4:DOW_PERIOD:0", {miz|!(y:num) (m:num) (d:num) (k:num).
    (day_of_week:num->num->num->num) (y:num) (m:num)
    ((d:num) + 7 * (k:num)) =
    (day_of_week:num->num->num->num) (y:num) (m:num) (d:num) [1]
proof
  !(k:num) (y:num) (m:num) (d:num).
      (day_of_week:num->num->num->num) (y:num) (m:num)
      ((d:num) + 7 * (k:num)) =
      (day_of_week:num->num->num->num) (y:num) (m:num) (d:num) [2]
  proof
    let k y m d be num;
    (7 * (k:num) +
    (cumulative_days:num->num) (y:num) +
    (cumdays_before:num->num->num) (y:num) (m:num) +
    (d:num)) MOD
    7 =
    ((cumulative_days:num->num) (y:num) +
    (cumdays_before:num->num->num) (y:num) (m:num) +
    (d:num)) MOD
    7 [3] by REWRITE_TAC [MOD_MULT_ADD];
    ((cumulative_days:num->num) (y:num) +
     (cumdays_before:num->num->num) (y:num) (m:num) +
     (d:num) +
     7 * (k:num)) MOD
    7 =
    ((cumulative_days:num->num) (y:num) +
     (cumdays_before:num->num->num) (y:num) (m:num) +
     (d:num)) MOD
    7 [4] by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [ARITH_RULE (parse_term "c + b + d + 7 * k = 7 * k + (c + b + d)")]),3;
    (5 +
     (cumulative_days:num->num) (y:num) +
     (cumdays_before:num->num->num) (y:num) (m:num) +
     (d:num) +
     7 * (k:num)) MOD
    7 =
    (5 +
     (cumulative_days:num->num) (y:num) +
     (cumdays_before:num->num->num) (y:num) (m:num) +
     (d:num)) MOD
    7 [5] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MOD_ADD_EQ_COMPAT),4;
    (((cumulative_days:num->num) (y:num) +
      (cumdays_before:num->num->num) (y:num) (m:num) +
      (d:num) +
      7 * (k:num)) +
     5) MOD
    7 =
    (((cumulative_days:num->num) (y:num) +
      (cumdays_before:num->num->num) (y:num) (m:num) +
      (d:num)) +
     5) MOD
    7 [6] by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ADD_SYM]),5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [day_of_week; day_number; day_of_year]),6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Doomsday date bounds: all doomsday dates are between 1 and 29             *)
(* ------------------------------------------------------------------------- *)

let DOOMSDAY_DATE_BOUND = Miz3_inline.prove
 (`!y m. 1 <= m /\ m <= 12 ==>
         1 <= doomsday_date y m /\ doomsday_date y m <= 29`,
  ("@binding:Examples/doomsday.ml:593:4:DOOMSDAY_DATE_BOUND:0", {miz|!(y:num) (m:num).
    1 <= (m:num) /\ (m:num) <= 12
    ==> 1 <= (doomsday_date:num->num->num) (y:num) (m:num) /\
        (doomsday_date:num->num->num) (y:num) (m:num) <= 29 [1]
proof
  !(y:num).
      (1 <= 0
       ==> 1 <= (doomsday_date:num->num->num) (y:num) 0 /\
           (doomsday_date:num->num->num) (y:num) 0 <= 29) /\
      (1 <= 1
       ==> 1 <= (doomsday_date:num->num->num) (y:num) 1 /\
           (doomsday_date:num->num->num) (y:num) 1 <= 29) /\
      (1 <= 2
       ==> 1 <= (doomsday_date:num->num->num) (y:num) 2 /\
           (doomsday_date:num->num->num) (y:num) 2 <= 29) /\
      (1 <= 3
       ==> 1 <= (doomsday_date:num->num->num) (y:num) 3 /\
           (doomsday_date:num->num->num) (y:num) 3 <= 29) /\
      (1 <= 4
       ==> 1 <= (doomsday_date:num->num->num) (y:num) 4 /\
           (doomsday_date:num->num->num) (y:num) 4 <= 29) /\
      (1 <= 5
       ==> 1 <= (doomsday_date:num->num->num) (y:num) 5 /\
           (doomsday_date:num->num->num) (y:num) 5 <= 29) /\
      (1 <= 6
       ==> 1 <= (doomsday_date:num->num->num) (y:num) 6 /\
           (doomsday_date:num->num->num) (y:num) 6 <= 29) /\
      (1 <= 7
       ==> 1 <= (doomsday_date:num->num->num) (y:num) 7 /\
           (doomsday_date:num->num->num) (y:num) 7 <= 29) /\
      (1 <= 8
       ==> 1 <= (doomsday_date:num->num->num) (y:num) 8 /\
           (doomsday_date:num->num->num) (y:num) 8 <= 29) /\
      (1 <= 9
       ==> 1 <= (doomsday_date:num->num->num) (y:num) 9 /\
           (doomsday_date:num->num->num) (y:num) 9 <= 29) /\
      (1 <= 10
       ==> 1 <= (doomsday_date:num->num->num) (y:num) 10 /\
           (doomsday_date:num->num->num) (y:num) 10 <= 29) /\
      (1 <= 11
       ==> 1 <= (doomsday_date:num->num->num) (y:num) 11 /\
           (doomsday_date:num->num->num) (y:num) 11 <= 29) /\
      (1 <= 12
       ==> 1 <= (doomsday_date:num->num->num) (y:num) 12 /\
           (doomsday_date:num->num->num) (y:num) 12 <= 29) [2]
  proof
    let y be num;
    (1 <= 0
    ==> 1 <=
     (if 0 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 0 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 0 = 3 then 7
      else if 0 = 4 then 4
      else if 0 = 5 then 9
      else if 0 = 6 then 6
      else if 0 = 7 then 11
      else if 0 = 8 then 8
      else if 0 = 9 then 5
      else if 0 = 10 then 10
      else if 0 = 11 then 7
      else 12) /\
     (if 0 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 0 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 0 = 3 then 7
      else if 0 = 4 then 4
      else if 0 = 5 then 9
      else if 0 = 6 then 6
      else if 0 = 7 then 11
      else if 0 = 8 then 8
      else if 0 = 9 then 5
      else if 0 = 10 then 10
      else if 0 = 11 then 7
      else 12) <=
     29) /\
    (1 <= 1
    ==> 1 <= (if (leap_year:num->bool) (y:num) then 4 else 3) /\
     (if (leap_year:num->bool) (y:num) then 4 else 3) <= 29) /\
    (1 <= 2
    ==> 1 <=
     (if 2 = 1
      then if (leap_year:num->bool) (y:num) then 4 else 3
      else if (leap_year:num->bool) (y:num) then 29 else 28) /\
     (if 2 = 1
      then if (leap_year:num->bool) (y:num) then 4 else 3
      else if (leap_year:num->bool) (y:num) then 29 else 28) <=
     29) /\
    (1 <= 3
    ==> 1 <=
     (if 3 = 1
      then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 3 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else 7) /\
     (if 3 = 1
      then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 3 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else 7) <=
     29) /\
    (1 <= 4
    ==> 1 <=
     (if 4 = 1
      then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 4 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else if 4 = 3 then 7 else 4) /\
     (if 4 = 1
      then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 4 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else if 4 = 3 then 7 else 4) <=
     29) /\
    (1 <= 5
    ==> 1 <=
     (if 5 = 1
      then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 5 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else if 5 = 3 then 7 else if 5 = 4 then 4 else 9) /\
     (if 5 = 1
      then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 5 = 2
           then if (leap_year:num->bool) (y:num) then 29 else 28
           else if 5 = 3 then 7 else if 5 = 4 then 4 else 9) <=
     29) /\
    (1 <= 6
    ==> 1 <=
     (if 6 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 6 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 6 = 3 then 7
      else if 6 = 4 then 4
      else if 6 = 5 then 9
      else 6) /\
     (if 6 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 6 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 6 = 3 then 7
      else if 6 = 4 then 4
      else if 6 = 5 then 9
      else 6) <=
     29) /\
    (1 <= 7
    ==> 1 <=
     (if 7 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 7 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 7 = 3 then 7
      else if 7 = 4 then 4
      else if 7 = 5 then 9
      else if 7 = 6 then 6
      else 11) /\
     (if 7 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 7 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 7 = 3 then 7
      else if 7 = 4 then 4
      else if 7 = 5 then 9
      else if 7 = 6 then 6
      else 11) <=
     29) /\
    (1 <= 8
    ==> 1 <=
     (if 8 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 8 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 8 = 3 then 7
      else if 8 = 4 then 4
      else if 8 = 5 then 9
      else if 8 = 6 then 6
      else if 8 = 7 then 11
      else 8) /\
     (if 8 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 8 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 8 = 3 then 7
      else if 8 = 4 then 4
      else if 8 = 5 then 9
      else if 8 = 6 then 6
      else if 8 = 7 then 11
      else 8) <=
     29) /\
    (1 <= 9
    ==> 1 <=
     (if 9 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 9 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 9 = 3 then 7
      else if 9 = 4 then 4
      else if 9 = 5 then 9
      else if 9 = 6 then 6
      else if 9 = 7 then 11
      else if 9 = 8 then 8
      else 5) /\
     (if 9 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 9 = 2 then if (leap_year:num->bool) (y:num)
                         then 29
                         else 28
      else if 9 = 3 then 7
      else if 9 = 4 then 4
      else if 9 = 5 then 9
      else if 9 = 6 then 6
      else if 9 = 7 then 11
      else if 9 = 8 then 8
      else 5) <=
     29) /\
    (1 <= 10
    ==> 1 <=
     (if 10 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 10 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 10 = 3 then 7
      else if 10 = 4 then 4
      else if 10 = 5 then 9
      else if 10 = 6 then 6
      else if 10 = 7 then 11
      else if 10 = 8 then 8
      else if 10 = 9 then 5
      else 10) /\
     (if 10 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 10 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 10 = 3 then 7
      else if 10 = 4 then 4
      else if 10 = 5 then 9
      else if 10 = 6 then 6
      else if 10 = 7 then 11
      else if 10 = 8 then 8
      else if 10 = 9 then 5
      else 10) <=
     29) /\
    (1 <= 11
    ==> 1 <=
     (if 11 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 11 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 11 = 3 then 7
      else if 11 = 4 then 4
      else if 11 = 5 then 9
      else if 11 = 6 then 6
      else if 11 = 7 then 11
      else if 11 = 8 then 8
      else if 11 = 9 then 5
      else if 11 = 10 then 10
      else 7) /\
     (if 11 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 11 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 11 = 3 then 7
      else if 11 = 4 then 4
      else if 11 = 5 then 9
      else if 11 = 6 then 6
      else if 11 = 7 then 11
      else if 11 = 8 then 8
      else if 11 = 9 then 5
      else if 11 = 10 then 10
      else 7) <=
     29) /\
    (1 <= 12
    ==> 1 <=
     (if 12 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 12 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 12 = 3 then 7
      else if 12 = 4 then 4
      else if 12 = 5 then 9
      else if 12 = 6 then 6
      else if 12 = 7 then 11
      else if 12 = 8 then 8
      else if 12 = 9 then 5
      else if 12 = 10 then 10
      else if 12 = 11 then 7
      else 12) /\
     (if 12 = 1 then if (leap_year:num->bool) (y:num) then 4 else 3
      else if 12 = 2 then if (leap_year:num->bool) (y:num)
                          then 29
                          else 28
      else if 12 = 3 then 7
      else if 12 = 4 then 4
      else if 12 = 5 then 9
      else if 12 = 6 then 6
      else if 12 = 7 then 11
      else if 12 = 8 then 8
      else if 12 = 9 then 5
      else if 12 = 10 then 10
      else if 12 = 11 then 7
      else 12) <=
     29) [3] by ARITH_TAC;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [doomsday_date]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MONTH_CASES_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The full doomsday algorithm: computes day of week for any valid date.     *)
(*                                                                           *)
(* Conway's mental process:                                                  *)
(*   1. Compute the year's doomsday from century anchor + year offset        *)
(*   2. Look up the doomsday date for the month (4/4, 6/6, 8/8, etc.)        *)
(*   3. Count the offset from the doomsday date to the target day            *)
(*   4. Add that offset (mod 7) to the year's doomsday                       *)
(*                                                                           *)
(* The +35 (= 5*7) is a safety offset to avoid natural number underflow      *)
(* when the target day is before the doomsday date in the month.             *)
(* ------------------------------------------------------------------------- *)

let doomsday_algorithm = new_definition
 `doomsday_algorithm y m d =
    (doomsday y + d + 35 - doomsday_date y m) MOD 7`;;

(* ------------------------------------------------------------------------- *)
(* THE FULL CORRECTNESS THEOREM: the doomsday algorithm computes the         *)
(* correct day of the week for every valid Gregorian date.                   *)
(* ------------------------------------------------------------------------- *)

let DOOMSDAY_ALGORITHM_CORRECT = Miz3_inline.prove
 (`!y m d. valid_date(y,m,d) ==>
           doomsday_algorithm y m d = day_of_week y m d`,
  ("@binding:Examples/doomsday.ml:620:4:DOOMSDAY_ALGORITHM_CORRECT:0", {miz|!(y:num) (m:num) (d:num).
    (valid_date:num#num#num->bool) ((y:num),(m:num),(d:num))
    ==> (doomsday_algorithm:num->num->num->num) (y:num) (m:num) (d:num) =
        (day_of_week:num->num->num->num) (y:num) (m:num) (d:num) [1]
proof
  let y m d be num;
  assume (valid_date:num#num#num->bool) ((y:num),(m:num),(d:num)) [2];
  (day_of_week:num->num->num->num) (y:num) (m:num) (d:num) =
  (day_of_week:num->num->num->num) (y:num) (m:num) ((d:num) + 7 * 5) [3]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [DOW_PERIOD]),2;
  (day_of_week:num->num->num->num) (y:num) (m:num) (d:num) =
  (day_of_week:num->num->num->num) (y:num) (m:num) ((d:num) + 35) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "d + 35 = d + 7 * 5")]),2,3;
  1 <= (m:num) /\
  (m:num) <= 12 /\
  1 <= (d:num) /\
  (d:num) <= (days_in_month:num->num->num) (y:num) (m:num)
  ==> 1 <= (m:num) /\
      (m:num) <= 12 /\
      (doomsday_date:num->num->num) (y:num) (m:num) <= (d:num) + 35 [5]
  proof
    assume 1 <= (m:num) /\
           (m:num) <= 12 /\
           1 <= (d:num) /\
           (d:num) <= (days_in_month:num->num->num) (y:num) (m:num) [6];
    (1 <= (m:num) /\ (m:num) <= 12
     ==> 1 <= (doomsday_date:num->num->num) (y:num) (m:num) /\
         (doomsday_date:num->num->num) (y:num) (m:num) <= 29)
    ==> 1 <= (m:num) /\
        (m:num) <= 12 /\
        (doomsday_date:num->num->num) (y:num) (m:num) <= (d:num) + 35 [7]
      by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "y:num"; parse_term "m:num"] DOOMSDAY_DATE_BOUND)),6,7;
  1 <= (m:num) /\
  (m:num) <= 12 /\
  (doomsday_date:num->num->num) (y:num) (m:num) <= (d:num) + 35 [8]
    by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [valid_date])),2,5;
  1 <= (m:num) /\
  (m:num) <= 12 /\
  1 <= (d:num) /\
  (d:num) <= (days_in_month:num->num->num) (y:num) (m:num)
  ==> (1 <= (m:num) /\ (m:num) <= 12
       ==> 1 <= (doomsday_date:num->num->num) (y:num) (m:num) /\
           (doomsday_date:num->num->num) (y:num) (m:num) <= 29)
  ==> (doomsday:num->num) (y:num) +
      (d:num) +
      35 - (doomsday_date:num->num->num) (y:num) (m:num) =
      (doomsday:num->num) (y:num) +
      ((d:num) + 35) - (doomsday_date:num->num->num) (y:num) (m:num) [9]
  proof
    assume 1 <= (m:num) /\
           (m:num) <= 12 /\
           1 <= (d:num) /\
           (d:num) <= (days_in_month:num->num->num) (y:num) (m:num) [10];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),10;
  (1 <= (m:num) /\ (m:num) <= 12
   ==> 1 <= (doomsday_date:num->num->num) (y:num) (m:num) /\
       (doomsday_date:num->num->num) (y:num) (m:num) <= 29)
  ==> (doomsday:num->num) (y:num) +
      (d:num) +
      35 - (doomsday_date:num->num->num) (y:num) (m:num) =
      (doomsday:num->num) (y:num) +
      ((d:num) + 35) - (doomsday_date:num->num->num) (y:num) (m:num) [11]
    by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [valid_date])),2,9;
  (doomsday:num->num) (y:num) +
  (d:num) +
  35 - (doomsday_date:num->num->num) (y:num) (m:num) =
  (doomsday:num->num) (y:num) +
  ((d:num) + 35) - (doomsday_date:num->num->num) (y:num) (m:num) [12]
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "y:num"; parse_term "m:num"] DOOMSDAY_DATE_BOUND)),2,11;
  ((MOD):num->num->num)
  ((doomsday:num->num) (y:num) +
   (d:num) +
   35 - (doomsday_date:num->num->num) (y:num) (m:num)) =
  ((MOD):num->num->num)
  ((doomsday:num->num) (y:num) +
   ((d:num) + 35) - (doomsday_date:num->num->num) (y:num) (m:num)) [13]
    by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),2,12;
  ((doomsday:num->num) (y:num) +
   (d:num) +
   35 - (doomsday_date:num->num->num) (y:num) (m:num)) MOD
  7 =
  ((doomsday:num->num) (y:num) +
   ((d:num) + 35) - (doomsday_date:num->num->num) (y:num) (m:num)) MOD
  7 [14] by MIZ3_HOL_BRANCHES [""] 1 (AP_THM_TAC),2,13;
  (day_of_week:num->num->num->num) (y:num) (m:num) ((d:num) + 35) =
  ((doomsday:num->num) (y:num) +
   ((d:num) + 35) - (doomsday_date:num->num->num) (y:num) (m:num)) MOD
  7
  ==> ((doomsday:num->num) (y:num) +
       (d:num) +
       35 - (doomsday_date:num->num->num) (y:num) (m:num)) MOD
      7 =
      (day_of_week:num->num->num->num) (y:num) (m:num) ((d:num) + 35) [15]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),2,14;
  (1 <= (m:num) /\
   (m:num) <= 12 /\
   (doomsday_date:num->num->num) (y:num) (m:num) <= (d:num) + 35
   ==> (day_of_week:num->num->num->num) (y:num) (m:num) ((d:num) + 35) =
       ((doomsday:num->num) (y:num) +
        ((d:num) + 35) - (doomsday_date:num->num->num) (y:num) (m:num)) MOD
       7)
  ==> ((doomsday:num->num) (y:num) +
       (d:num) +
       35 - (doomsday_date:num->num->num) (y:num) (m:num)) MOD
      7 =
      (day_of_week:num->num->num->num) (y:num) (m:num) ((d:num) + 35) [16]
    by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),2,8,15;
  ((doomsday:num->num) (y:num) +
   (d:num) +
   35 - (doomsday_date:num->num->num) (y:num) (m:num)) MOD
  7 =
  (day_of_week:num->num->num->num) (y:num) (m:num) ((d:num) + 35) [17] by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "y:num"; parse_term "m:num"; parse_term "d + 35"]
     DOW_FROM_DOOMSDAY)),2,16;
  ((doomsday:num->num) (y:num) +
   (d:num) +
   35 - (doomsday_date:num->num->num) (y:num) (m:num)) MOD
  7 =
  (day_of_week:num->num->num->num) (y:num) (m:num) (d:num) [18] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "day_of_week y m d = day_of_week y m (d + 35)")
  SUBST1_TAC),2,4,17;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [doomsday_algorithm]),2,18;
|miz}));;

(* ========================================================================= *)
(* Part 8: Enumerated day type with named output and evaluation              *)
(* ========================================================================= *)

let day_INDUCT,day_RECURSION = define_type
  "day = Sunday | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday";;

(* Conway's names:
 * Noneday Oneday Twosday Treblesday Foursday Fiveday Sixturday
 *)

let dayname = new_definition
 `dayname n = if n = 0 then Sunday
              else if n = 1 then Monday
              else if n = 2 then Tuesday
              else if n = 3 then Wednesday
              else if n = 4 then Thursday
              else if n = 5 then Friday
              else Saturday`;;

let doomsday_day = new_definition
 `doomsday_day y m d = dayname(doomsday_algorithm y m d)`;;

let DOOMSDAY_DAY_CORRECT = Miz3_inline.prove
 (`!y m d. valid_date(y,m,d)
           ==> doomsday_day y m d = dayname(day_of_week y m d)`,
  ("@binding:Examples/doomsday.ml:662:4:DOOMSDAY_DAY_CORRECT:0", {miz|!(y:num) (m:num) (d:num).
    (valid_date:num#num#num->bool) ((y:num),(m:num),(d:num))
    ==> (doomsday_day:num->num->num->day) (y:num) (m:num) (d:num) =
        (dayname:num->day)
        ((day_of_week:num->num->num->num) (y:num) (m:num) (d:num)) [1]
proof
  !(y:num) (m:num) (d:num).
      (valid_date:num#num#num->bool) ((y:num),(m:num),(d:num))
      ==> (dayname:num->day)
          ((doomsday_algorithm:num->num->num->num) (y:num) (m:num)
          (d:num)) =
          (dayname:num->day)
          ((day_of_week:num->num->num->num) (y:num) (m:num) (d:num)) [2]
    by MESON_TAC [DOOMSDAY_ALGORITHM_CORRECT];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [doomsday_day]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Evaluation conversion for doomsday_day.                                   *)
(* Usage: DOOMSDAY_DAY_CONV `doomsday_day 1966 12 14`                        *)
(*   |- doomsday_day 1966 12 14 = Wednesday                                  *)
(* ------------------------------------------------------------------------- *)

let DOOMSDAY_DAY_CONV =
  let cs = Compute.bool_compset () in
  Compute.set_skip cs `COND:bool->num->num->num` (Some 1);
  Compute.set_skip cs `COND:bool->day->day->day` (Some 1);
  num_compute_add_convs cs;
  Compute.add_thms [doomsday_day; doomsday_algorithm; doomsday; century_anchor;
                    doomsday_date; LEAP_YEAR_MOD; dayname] cs;
  Compute.WEAK_CBV_CONV cs;;

(* ------------------------------------------------------------------------- *)
(* Famous dates with named days                                              *)
(* ------------------------------------------------------------------------- *)

let DAY_1776_7_4 = Miz3_inline.prove
 (`doomsday_day 1776 7 4 = Thursday`,
  ("@binding:Examples/doomsday.ml:687:4:DAY_1776_7_4:0", {miz|(doomsday_day:num->num->num->day) 1776 7 4 = (Thursday:day) [1] by CONV_TAC DOOMSDAY_DAY_CONV;
|miz}));;

let DAY_1969_7_20 = Miz3_inline.prove
 (`doomsday_day 1969 7 20 = Sunday`,
  ("@binding:Examples/doomsday.ml:691:4:DAY_1969_7_20:0", {miz|(doomsday_day:num->num->num->day) 1969 7 20 = (Sunday:day) [1] by CONV_TAC DOOMSDAY_DAY_CONV;
|miz}));;

let DAY_1989_11_9 = Miz3_inline.prove
 (`doomsday_day 1989 11 9 = Thursday`,
  ("@binding:Examples/doomsday.ml:695:4:DAY_1989_11_9:0", {miz|(doomsday_day:num->num->num->day) 1989 11 9 = (Thursday:day) [1] by CONV_TAC DOOMSDAY_DAY_CONV;
|miz}));;

let DAY_2000_1_1 = Miz3_inline.prove
 (`doomsday_day 2000 1 1 = Saturday`,
  ("@binding:Examples/doomsday.ml:699:4:DAY_2000_1_1:0", {miz|(doomsday_day:num->num->num->day) 2000 1 1 = (Saturday:day) [1] by CONV_TAC DOOMSDAY_DAY_CONV;
|miz}));;

let DAY_2026_3_26 = Miz3_inline.prove
 (`doomsday_day 2026 3 26 = Thursday`,
  ("@binding:Examples/doomsday.ml:703:4:DAY_2026_3_26:0", {miz|(doomsday_day:num->num->num->day) 2026 3 26 = (Thursday:day) [1] by CONV_TAC DOOMSDAY_DAY_CONV;
|miz}));;

let DAY_1966_12_14 = Miz3_inline.prove
 (`doomsday_day 1966 12 14 = Wednesday`,
  ("@binding:Examples/doomsday.ml:707:4:DAY_1966_12_14:0", {miz|(doomsday_day:num->num->num->day) 1966 12 14 = (Wednesday:day) [1] by CONV_TAC DOOMSDAY_DAY_CONV;
|miz}));;

let DAY_2005_03_25 = Miz3_inline.prove
 (`doomsday_day 2005 03 25 = Friday`,
  ("@binding:Examples/doomsday.ml:711:4:DAY_2005_03_25:0", {miz|(doomsday_day:num->num->num->day) 2005 3 25 = (Friday:day) [1] by CONV_TAC DOOMSDAY_DAY_CONV;
|miz}));;

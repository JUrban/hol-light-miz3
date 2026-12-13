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
  ("@binding:Examples/doomsday.ml:18:4:LEAP_YEAR_MOD:0", {miz|!y. (leap_year y <=> y MOD 4 = 0 /\ ~(y MOD 100 = 0) \/ y MOD 400 = 0)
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
  ("@binding:Examples/doomsday.ml:62:4:LEAP_YEAR_2000:0", {miz|leap_year 2000 by (REWRITE_TAC [LEAP_YEAR_MOD] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let NOT_LEAP_YEAR_1900 = Miz3_inline.prove
 (`~(leap_year 1900)`,
  ("@binding:Examples/doomsday.ml:66:4:NOT_LEAP_YEAR_1900:0", {miz|~leap_year 1900 by (REWRITE_TAC [LEAP_YEAR_MOD] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let LEAP_YEAR_2024 = Miz3_inline.prove
 (`leap_year 2024`,
  ("@binding:Examples/doomsday.ml:70:4:LEAP_YEAR_2024:0", {miz|leap_year 2024 by (REWRITE_TAC [LEAP_YEAR_MOD] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let NOT_LEAP_YEAR_2023 = Miz3_inline.prove
 (`~(leap_year 2023)`,
  ("@binding:Examples/doomsday.ml:74:4:NOT_LEAP_YEAR_2023:0", {miz|~leap_year 2023 by (REWRITE_TAC [LEAP_YEAR_MOD] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let NOT_LEAP_YEAR_2100 = Miz3_inline.prove
 (`~(leap_year 2100)`,
  ("@binding:Examples/doomsday.ml:78:4:NOT_LEAP_YEAR_2100:0", {miz|~leap_year 2100 by (REWRITE_TAC [LEAP_YEAR_MOD] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let LEAP_YEAR_2400 = Miz3_inline.prove
 (`leap_year 2400`,
  ("@binding:Examples/doomsday.ml:82:4:LEAP_YEAR_2400:0", {miz|leap_year 2400 by (REWRITE_TAC [LEAP_YEAR_MOD] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

(* Useful tactic for 12-month case splits *)
let MONTH_CASES_TAC =
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ_ALT; ARITH_RULE `n <= 12 <=> n < 13`] THEN
  CONV_TAC EXPAND_CASES_CONV;;

(* Days in month bounds *)
let DAYS_IN_MONTH_POS = Miz3_inline.prove
 (`!y m. 1 <= m /\ m <= 12 ==> 1 <= days_in_month y m`,
  ("@binding:Examples/doomsday.ml:92:4:DAYS_IN_MONTH_POS:0", {miz|forall y m. 1 <= m /\ m <= 12 ==> 1 <= days_in_month y m
proof
  now [sufficient]
    let y be num;
    thus (1 <= 0 ==> 1 <= days_in_month y 0) /\
    (1 <= 1 ==> 1 <= days_in_month y 1) /\
    (1 <= 2 ==> 1 <= days_in_month y 2) /\
    (1 <= 3 ==> 1 <= days_in_month y 3) /\
    (1 <= 4 ==> 1 <= days_in_month y 4) /\
    (1 <= 5 ==> 1 <= days_in_month y 5) /\
    (1 <= 6 ==> 1 <= days_in_month y 6) /\
    (1 <= 7 ==> 1 <= days_in_month y 7) /\
    (1 <= 8 ==> 1 <= days_in_month y 8) /\
    (1 <= 9 ==> 1 <= days_in_month y 9) /\
    (1 <= 10 ==> 1 <= days_in_month y 10) /\
    (1 <= 11 ==> 1 <= days_in_month y 11) /\
    (1 <= 12 ==> 1 <= days_in_month y 12) by (REWRITE_TAC [days_in_month] THEN ARITH_TAC);
  end;
qed by MONTH_CASES_TAC, sufficient;
|miz}));;

let DAYS_IN_MONTH_UPPER = Miz3_inline.prove
 (`!y m. days_in_month y m <= 31`,
  ("@binding:Examples/doomsday.ml:97:4:DAYS_IN_MONTH_UPPER:0", {miz|forall y m. days_in_month y m <= 31
proof
  let y m be num;
  now [branch]
    assume m = 1 [hyp];
    thus 31 <= 31 by ARITH_TAC, hyp;
  end;
  now [branch2]
    assume ~(m = 1) [hyp2];
    assume m = 2 [hyp3];
    assume leap_year y [hyp4];
    thus 29 <= 31 by ARITH_TAC, hyp2, hyp3, hyp4;
  end;
  now [branch3]
    assume ~(m = 1) [hyp5];
    assume m = 2 [hyp6];
    assume ~leap_year y [hyp7];
    thus 28 <= 31 by ARITH_TAC, hyp5, hyp6, hyp7;
  end;
  now [branch4]
    assume ~(m = 1) [hyp8];
    assume ~(m = 2) [hyp9];
    assume m = 3 [hyp10];
    thus 31 <= 31 by ARITH_TAC, hyp8, hyp9, hyp10;
  end;
  now [branch5]
    assume ~(m = 1) [hyp11];
    assume ~(m = 2) [hyp12];
    assume ~(m = 3) [hyp13];
    assume m = 4 [hyp14];
    thus 30 <= 31 by ARITH_TAC, hyp11, hyp12, hyp13, hyp14;
  end;
  now [branch6]
    assume ~(m = 1) [hyp15];
    assume ~(m = 2) [hyp16];
    assume ~(m = 3) [hyp17];
    assume ~(m = 4) [hyp18];
    assume m = 5 [hyp19];
    thus 31 <= 31 by ARITH_TAC, hyp15, hyp16, hyp17, hyp18, hyp19;
  end;
  now [branch7]
    assume ~(m = 1) [hyp20];
    assume ~(m = 2) [hyp21];
    assume ~(m = 3) [hyp22];
    assume ~(m = 4) [hyp23];
    assume ~(m = 5) [hyp24];
    assume m = 6 [hyp25];
    thus 30 <= 31 by ARITH_TAC, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25;
  end;
  now [branch8]
    assume ~(m = 1) [hyp26];
    assume ~(m = 2) [hyp27];
    assume ~(m = 3) [hyp28];
    assume ~(m = 4) [hyp29];
    assume ~(m = 5) [hyp30];
    assume ~(m = 6) [hyp31];
    assume m = 7 [hyp32];
    thus 31 <= 31 by ARITH_TAC, hyp26, hyp27, hyp28, hyp29, hyp30, hyp31, hyp32;
  end;
  now [branch9]
    assume ~(m = 1) [hyp33];
    assume ~(m = 2) [hyp34];
    assume ~(m = 3) [hyp35];
    assume ~(m = 4) [hyp36];
    assume ~(m = 5) [hyp37];
    assume ~(m = 6) [hyp38];
    assume ~(m = 7) [hyp39];
    assume m = 8 [hyp40];
    thus 31 <= 31 by ARITH_TAC, hyp33, hyp34, hyp35, hyp36, hyp37, hyp38, hyp39, hyp40;
  end;
  now [branch10]
    assume ~(m = 1) [hyp41];
    assume ~(m = 2) [hyp42];
    assume ~(m = 3) [hyp43];
    assume ~(m = 4) [hyp44];
    assume ~(m = 5) [hyp45];
    assume ~(m = 6) [hyp46];
    assume ~(m = 7) [hyp47];
    assume ~(m = 8) [hyp48];
    assume m = 9 [hyp49];
    thus 30 <= 31 by ARITH_TAC, hyp41, hyp42, hyp43, hyp44, hyp45, hyp46, hyp47, hyp48, hyp49;
  end;
  now [branch11]
    assume ~(m = 1) [hyp50];
    assume ~(m = 2) [hyp51];
    assume ~(m = 3) [hyp52];
    assume ~(m = 4) [hyp53];
    assume ~(m = 5) [hyp54];
    assume ~(m = 6) [hyp55];
    assume ~(m = 7) [hyp56];
    assume ~(m = 8) [hyp57];
    assume ~(m = 9) [hyp58];
    assume m = 10 [hyp59];
    thus 31 <= 31 by ARITH_TAC, hyp50, hyp51, hyp52, hyp53, hyp54, hyp55, hyp56, hyp57, hyp58, hyp59;
  end;
  now [branch12]
    assume ~(m = 1) [hyp60];
    assume ~(m = 2) [hyp61];
    assume ~(m = 3) [hyp62];
    assume ~(m = 4) [hyp63];
    assume ~(m = 5) [hyp64];
    assume ~(m = 6) [hyp65];
    assume ~(m = 7) [hyp66];
    assume ~(m = 8) [hyp67];
    assume ~(m = 9) [hyp68];
    assume ~(m = 10) [hyp69];
    assume m = 11 [hyp70];
    thus 30 <= 31 by ARITH_TAC, hyp60, hyp61, hyp62, hyp63, hyp64, hyp65, hyp66, hyp67, hyp68, hyp69, hyp70;
  end;
  now [branch13]
    assume ~(m = 1) [hyp71];
    assume ~(m = 2) [hyp72];
    assume ~(m = 3) [hyp73];
    assume ~(m = 4) [hyp74];
    assume ~(m = 5) [hyp75];
    assume ~(m = 6) [hyp76];
    assume ~(m = 7) [hyp77];
    assume ~(m = 8) [hyp78];
    assume ~(m = 9) [hyp79];
    assume ~(m = 10) [hyp80];
    assume ~(m = 11) [hyp81];
    assume m = 12 [hyp82];
    thus 31 <= 31 by ARITH_TAC, hyp71, hyp72, hyp73, hyp74, hyp75, hyp76, hyp77, hyp78, hyp79, hyp80, hyp81, hyp82;
  end;
  now [branch14]
    assume ~(m = 1) [hyp83];
    assume ~(m = 2) [hyp84];
    assume ~(m = 3) [hyp85];
    assume ~(m = 4) [hyp86];
    assume ~(m = 5) [hyp87];
    assume ~(m = 6) [hyp88];
    assume ~(m = 7) [hyp89];
    assume ~(m = 8) [hyp90];
    assume ~(m = 9) [hyp91];
    assume ~(m = 10) [hyp92];
    assume ~(m = 11) [hyp93];
    assume ~(m = 12) [hyp94];
    thus 0 <= 31 by ARITH_TAC, hyp83, hyp84, hyp85, hyp86, hyp87, hyp88, hyp89, hyp90, hyp91, hyp92, hyp93, hyp94;
  end;
  (if m = 1 then 31
   else if m = 2 then if leap_year y then 29 else 28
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
   else 0) <=
  31 [sufficient] by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [])), branch, branch2, branch3, branch4, branch5, branch6, branch7, branch8, branch9, branch10, branch11, branch12, branch13, branch14;
qed by REWRITE_TAC [days_in_month], sufficient;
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
  ("@binding:Examples/doomsday.ml:134:4:CUMDAYS_BEFORE_STEP:0", {miz|!y m. (1 <= m /\ m <= 12
==> cumdays_before y (m + 1) = cumdays_before y m + days_in_month y m)
proof
  now [sufficient]
    let y be num;
    thus (1 <= 0
     ==> cumdays_before y (0 + 1) = cumdays_before y 0 + days_in_month y 0) /\
    (1 <= 1
     ==> cumdays_before y (1 + 1) = cumdays_before y 1 + days_in_month y 1) /\
    (1 <= 2
     ==> cumdays_before y (2 + 1) = cumdays_before y 2 + days_in_month y 2) /\
    (1 <= 3
     ==> cumdays_before y (3 + 1) = cumdays_before y 3 + days_in_month y 3) /\
    (1 <= 4
     ==> cumdays_before y (4 + 1) = cumdays_before y 4 + days_in_month y 4) /\
    (1 <= 5
     ==> cumdays_before y (5 + 1) = cumdays_before y 5 + days_in_month y 5) /\
    (1 <= 6
     ==> cumdays_before y (6 + 1) = cumdays_before y 6 + days_in_month y 6) /\
    (1 <= 7
     ==> cumdays_before y (7 + 1) = cumdays_before y 7 + days_in_month y 7) /\
    (1 <= 8
     ==> cumdays_before y (8 + 1) = cumdays_before y 8 + days_in_month y 8) /\
    (1 <= 9
     ==> cumdays_before y (9 + 1) = cumdays_before y 9 + days_in_month y 9) /\
    (1 <= 10
     ==> cumdays_before y (10 + 1) =
         cumdays_before y 10 + days_in_month y 10) /\
    (1 <= 11
     ==> cumdays_before y (11 + 1) =
         cumdays_before y 11 + days_in_month y 11) /\
    (1 <= 12
     ==> cumdays_before y (12 + 1) =
         cumdays_before y 12 + days_in_month y 12) by (REWRITE_TAC [cumdays_before; days_in_month] THEN ARITH_TAC);
  end;
qed by MONTH_CASES_TAC, sufficient;
|miz}));;

(* Days in year equals sum of all monthly days *)
let DAYS_IN_YEAR_SUM = Miz3_inline.prove
 (`!y. days_in_year y = cumdays_before y 13`,
  ("@binding:Examples/doomsday.ml:141:4:DAYS_IN_YEAR_SUM:0", {miz|forall y. days_in_year y = cumdays_before y 13
proof
  let y be num;
qed by (REWRITE_TAC [days_in_year; cumdays_before] THEN CONV_TAC NUM_REDUCE_CONV);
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
  ("@binding:Examples/doomsday.ml:218:4:VALID_DOOMSDAY:0", {miz|forall y m. 1 <= m /\ m <= 12 ==> valid_date (y,m,doomsday_date y m)
proof
  now [sufficient]
    let y be num;
    thus (1 <= 0 ==> valid_date (y,0,doomsday_date y 0)) /\
    (1 <= 1 ==> valid_date (y,1,doomsday_date y 1)) /\
    (1 <= 2 ==> valid_date (y,2,doomsday_date y 2)) /\
    (1 <= 3 ==> valid_date (y,3,doomsday_date y 3)) /\
    (1 <= 4 ==> valid_date (y,4,doomsday_date y 4)) /\
    (1 <= 5 ==> valid_date (y,5,doomsday_date y 5)) /\
    (1 <= 6 ==> valid_date (y,6,doomsday_date y 6)) /\
    (1 <= 7 ==> valid_date (y,7,doomsday_date y 7)) /\
    (1 <= 8 ==> valid_date (y,8,doomsday_date y 8)) /\
    (1 <= 9 ==> valid_date (y,9,doomsday_date y 9)) /\
    (1 <= 10 ==> valid_date (y,10,doomsday_date y 10)) /\
    (1 <= 11 ==> valid_date (y,11,doomsday_date y 11)) /\
    (1 <= 12 ==> valid_date (y,12,doomsday_date y 12)) by (REWRITE_TAC [valid_date; doomsday_date; days_in_month] THEN ARITH_TAC);
  end;
qed by MONTH_CASES_TAC, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Helper: equal MOD propagates through addition                             *)
(* ------------------------------------------------------------------------- *)

let MOD_ADD_EQ_COMPAT = Miz3_inline.prove
 (`!a b c n. a MOD n = b MOD n ==> (c + a) MOD n = (c + b) MOD n`,
  ("@binding:Examples/doomsday.ml:228:4:MOD_ADD_EQ_COMPAT:0", {miz|forall a b c n. a MOD n = b MOD n ==> (c + a) MOD n = (c + b) MOD n
proof
  let a b c n be num;
  assume a MOD n = b MOD n [hyp];
qed by (ONCE_REWRITE_TAC [GSYM MOD_ADD_MOD] THEN ASM_REWRITE_TAC []), hyp;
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
  ("@binding:Examples/doomsday.ml:242:4:YEAR_DOOMSDAY_EQ_DOW:0", {miz|!y m.
    1 <= m /\ m <= 12
    ==> day_of_week y m (doomsday_date y m) = year_doomsday y [1]
proof
  !y.
      (1 <= 0
       ==> day_of_week y 0 (doomsday_date y 0) = year_doomsday y) /\
      (1 <= 1
       ==> day_of_week y 1 (doomsday_date y 1) = year_doomsday y) /\
      (1 <= 2
       ==> day_of_week y 2 (doomsday_date y 2) = year_doomsday y) /\
      (1 <= 3
       ==> day_of_week y 3 (doomsday_date y 3) = year_doomsday y) /\
      (1 <= 4
       ==> day_of_week y 4 (doomsday_date y 4) = year_doomsday y) /\
      (1 <= 5
       ==> day_of_week y 5 (doomsday_date y 5) = year_doomsday y) /\
      (1 <= 6
       ==> day_of_week y 6 (doomsday_date y 6) = year_doomsday y) /\
      (1 <= 7
       ==> day_of_week y 7 (doomsday_date y 7) = year_doomsday y) /\
      (1 <= 8
       ==> day_of_week y 8 (doomsday_date y 8) = year_doomsday y) /\
      (1 <= 9
       ==> day_of_week y 9 (doomsday_date y 9) = year_doomsday y) /\
      (1 <= 10
       ==> day_of_week y 10 (doomsday_date y 10) = year_doomsday y) /\
      (1 <= 11
       ==> day_of_week y 11 (doomsday_date y 11) = year_doomsday y) /\
      (1 <= 12
       ==> day_of_week y 12 (doomsday_date y 12) = year_doomsday y) [2]
  proof
    let y be num;
    leap_year y
    ==> ((cumulative_days y + 0 + 4) + 5) MOD 7 =
    (cumulative_days y + (if T then 2 else 1)) MOD 7 /\
    ((cumulative_days y + 31 + (if T then 29 else 28)) + 5) MOD 7 =
    (cumulative_days y + (if T then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if T then 60 else 59) + 7) + 5) MOD 7 =
    (cumulative_days y + (if T then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if T then 91 else 90) + 4) + 5) MOD 7 =
    (cumulative_days y + (if T then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if T then 121 else 120) + 9) + 5) MOD 7 =
    (cumulative_days y + (if T then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if T then 152 else 151) + 6) + 5) MOD 7 =
    (cumulative_days y + (if T then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if T then 182 else 181) + 11) + 5) MOD 7 =
    (cumulative_days y + (if T then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if T then 213 else 212) + 8) + 5) MOD 7 =
    (cumulative_days y + (if T then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if T then 244 else 243) + 5) + 5) MOD 7 =
    (cumulative_days y + (if T then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if T then 274 else 273) + 10) + 5) MOD 7 =
    (cumulative_days y + (if T then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if T then 305 else 304) + 7) + 5) MOD 7 =
    (cumulative_days y + (if T then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if T then 335 else 334) + 12) + 5) MOD 7 =
    (cumulative_days y + (if T then 2 else 1)) MOD 7 [3]
    proof
      assume leap_year y [4];
      (cumulative_days y MOD 7 + 9 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 2 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 65 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 2 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 72 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 2 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 100 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 2 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 135 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 2 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 163 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 2 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 198 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 2 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 226 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 2 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 254 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 2 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 289 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 2 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 317 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 2 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 352 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 2 MOD 7) MOD 7 [5]
        by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),4;
      (cumulative_days y + 9) MOD 7 = (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 65) MOD 7 = (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 72) MOD 7 = (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 100) MOD 7 = (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 135) MOD 7 = (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 163) MOD 7 = (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 198) MOD 7 = (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 226) MOD 7 = (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 254) MOD 7 = (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 289) MOD 7 = (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 317) MOD 7 = (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 352) MOD 7 = (cumulative_days y + 2) MOD 7 [6]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM MOD_ADD_MOD]),4,5;
      (cumulative_days y + 4 + 5) MOD 7 = (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 60 + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 67 + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 95 + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 130 + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 158 + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 193 + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 221 + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 249 + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 284 + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 312 + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      (cumulative_days y + 347 + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 [7]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),4,6;
      ((cumulative_days y + 4) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 60) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 67) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 95) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 130) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 158) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 193) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 221) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 249) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 284) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 312) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 347) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM ADD_ASSOC]),4,7;
      ((cumulative_days y + 0 + 4) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 31 + 29) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 60 + 7) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 91 + 4) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 121 + 9) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 152 + 6) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 182 + 11) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 213 + 8) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 244 + 5) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 274 + 10) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 305 + 7) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 /\
      ((cumulative_days y + 335 + 12) + 5) MOD 7 =
      (cumulative_days y + 2) MOD 7 [9]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),4,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,9;
    ~leap_year y
    ==> ((cumulative_days y + 0 + 3) + 5) MOD 7 =
    (cumulative_days y + (if F then 2 else 1)) MOD 7 /\
    ((cumulative_days y + 31 + (if F then 29 else 28)) + 5) MOD 7 =
    (cumulative_days y + (if F then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if F then 60 else 59) + 7) + 5) MOD 7 =
    (cumulative_days y + (if F then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if F then 91 else 90) + 4) + 5) MOD 7 =
    (cumulative_days y + (if F then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if F then 121 else 120) + 9) + 5) MOD 7 =
    (cumulative_days y + (if F then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if F then 152 else 151) + 6) + 5) MOD 7 =
    (cumulative_days y + (if F then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if F then 182 else 181) + 11) + 5) MOD 7 =
    (cumulative_days y + (if F then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if F then 213 else 212) + 8) + 5) MOD 7 =
    (cumulative_days y + (if F then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if F then 244 else 243) + 5) + 5) MOD 7 =
    (cumulative_days y + (if F then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if F then 274 else 273) + 10) + 5) MOD 7 =
    (cumulative_days y + (if F then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if F then 305 else 304) + 7) + 5) MOD 7 =
    (cumulative_days y + (if F then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if F then 335 else 334) + 12) + 5) MOD 7 =
    (cumulative_days y + (if F then 2 else 1)) MOD 7 [10]
    proof
      assume ~leap_year y [11];
      (cumulative_days y MOD 7 + 8 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 1 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 64 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 1 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 71 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 1 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 99 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 1 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 134 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 1 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 162 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 1 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 197 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 1 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 225 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 1 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 253 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 1 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 288 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 1 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 316 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 1 MOD 7) MOD 7 /\
      (cumulative_days y MOD 7 + 351 MOD 7) MOD 7 =
      (cumulative_days y MOD 7 + 1 MOD 7) MOD 7 [12]
        by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),11;
      (cumulative_days y + 8) MOD 7 = (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 64) MOD 7 = (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 71) MOD 7 = (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 99) MOD 7 = (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 134) MOD 7 = (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 162) MOD 7 = (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 197) MOD 7 = (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 225) MOD 7 = (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 253) MOD 7 = (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 288) MOD 7 = (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 316) MOD 7 = (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 351) MOD 7 = (cumulative_days y + 1) MOD 7 [13]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM MOD_ADD_MOD]),11,12;
      (cumulative_days y + 3 + 5) MOD 7 = (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 59 + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 66 + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 94 + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 129 + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 157 + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 192 + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 220 + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 248 + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 283 + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 311 + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      (cumulative_days y + 346 + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 [14]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),11,13;
      ((cumulative_days y + 3) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 59) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 66) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 94) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 129) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 157) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 192) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 220) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 248) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 283) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 311) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 346) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 [15]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM ADD_ASSOC]),11,14;
      ((cumulative_days y + 0 + 3) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 31 + 28) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 59 + 7) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 90 + 4) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 120 + 9) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 151 + 6) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 181 + 11) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 212 + 8) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 243 + 5) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 273 + 10) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 304 + 7) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 /\
      ((cumulative_days y + 334 + 12) + 5) MOD 7 =
      (cumulative_days y + 1) MOD 7 [16]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),11,15;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),11,16;
    ((cumulative_days y + 0 + (if leap_year y then 4 else 3)) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7 /\
    ((cumulative_days y + 31 + (if leap_year y then 29 else 28)) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if leap_year y then 60 else 59) + 7) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if leap_year y then 91 else 90) + 4) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if leap_year y then 121 else 120) + 9) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if leap_year y then 152 else 151) + 6) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if leap_year y then 182 else 181) + 11) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if leap_year y then 213 else 212) + 8) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if leap_year y then 244 else 243) + 5) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if leap_year y then 274 else 273) + 10) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if leap_year y then 305 else 304) + 7) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7 /\
    ((cumulative_days y + (if leap_year y then 335 else 334) + 12) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7 [17]
      by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,10;
    (1 <= 0
    ==> ((cumulative_days y +
    (if 0 <= 1 then 0
     else if 0 = 2 then 31
     else if 0 = 3 then if leap_year y then 60 else 59
     else if 0 = 4 then if leap_year y then 91 else 90
     else if 0 = 5 then if leap_year y then 121 else 120
     else if 0 = 6 then if leap_year y then 152 else 151
     else if 0 = 7 then if leap_year y then 182 else 181
     else if 0 = 8 then if leap_year y then 213 else 212
     else if 0 = 9 then if leap_year y then 244 else 243
     else if 0 = 10 then if leap_year y then 274 else 273
     else if 0 = 11 then if leap_year y then 305 else 304
     else if 0 = 12 then if leap_year y then 335 else 334
     else if leap_year y then 366
     else 365) +
    (if 0 = 1 then if leap_year y then 4 else 3
     else if 0 = 2 then if leap_year y then 29 else 28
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
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 1
    ==> ((cumulative_days y +
    (if 1 <= 1 then 0
     else if 1 = 2 then 31
     else if 1 = 3 then if leap_year y then 60 else 59
     else if 1 = 4 then if leap_year y then 91 else 90
     else if 1 = 5 then if leap_year y then 121 else 120
     else if 1 = 6 then if leap_year y then 152 else 151
     else if 1 = 7 then if leap_year y then 182 else 181
     else if 1 = 8 then if leap_year y then 213 else 212
     else if 1 = 9 then if leap_year y then 244 else 243
     else if 1 = 10 then if leap_year y then 274 else 273
     else if 1 = 11 then if leap_year y then 305 else 304
     else if 1 = 12 then if leap_year y then 335 else 334
     else if leap_year y then 366
     else 365) +
    (if leap_year y then 4 else 3)) +
    5) MOD
    7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 2
    ==> ((cumulative_days y +
    (if 2 <= 1 then 0 else 31) +
    (if 2 = 1
     then if leap_year y then 4 else 3
     else if leap_year y then 29 else 28)) +
    5) MOD
    7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 3
    ==> ((cumulative_days y +
    (if 3 <= 1
     then 0
     else if 3 = 2 then 31 else if leap_year y then 60 else 59) +
    (if 3 = 1
     then if leap_year y then 4 else 3
     else if 3 = 2 then if leap_year y then 29 else 28 else 7)) +
    5) MOD
    7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 4
    ==> ((cumulative_days y +
    (if 4 <= 1
     then 0
     else if 4 = 2
       then 31
       else if 4 = 3
            then if leap_year y then 60 else 59
            else if leap_year y then 91 else 90) +
    (if 4 = 1
     then if leap_year y then 4 else 3
     else if 4 = 2
       then if leap_year y then 29 else 28
       else if 4 = 3 then 7 else 4)) +
    5) MOD
    7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 5
    ==> ((cumulative_days y +
    (if 5 <= 1 then 0
     else if 5 = 2 then 31
     else if 5 = 3 then if leap_year y then 60 else 59
     else if 5 = 4 then if leap_year y then 91 else 90
     else if leap_year y then 121
     else 120) +
    (if 5 = 1
     then if leap_year y then 4 else 3
     else if 5 = 2
       then if leap_year y then 29 else 28
       else if 5 = 3 then 7 else if 5 = 4 then 4 else 9)) +
    5) MOD
    7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 6
    ==> ((cumulative_days y +
    (if 6 <= 1 then 0
     else if 6 = 2 then 31
     else if 6 = 3 then if leap_year y then 60 else 59
     else if 6 = 4 then if leap_year y then 91 else 90
     else if 6 = 5 then if leap_year y then 121 else 120
     else if leap_year y then 152
     else 151) +
    (if 6 = 1 then if leap_year y then 4 else 3
     else if 6 = 2 then if leap_year y then 29 else 28
     else if 6 = 3 then 7
     else if 6 = 4 then 4
     else if 6 = 5 then 9
     else 6)) +
    5) MOD
    7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 7
    ==> ((cumulative_days y +
    (if 7 <= 1 then 0
     else if 7 = 2 then 31
     else if 7 = 3 then if leap_year y then 60 else 59
     else if 7 = 4 then if leap_year y then 91 else 90
     else if 7 = 5 then if leap_year y then 121 else 120
     else if 7 = 6 then if leap_year y then 152 else 151
     else if leap_year y then 182
     else 181) +
    (if 7 = 1 then if leap_year y then 4 else 3
     else if 7 = 2 then if leap_year y then 29 else 28
     else if 7 = 3 then 7
     else if 7 = 4 then 4
     else if 7 = 5 then 9
     else if 7 = 6 then 6
     else 11)) +
    5) MOD
    7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 8
    ==> ((cumulative_days y +
    (if 8 <= 1 then 0
     else if 8 = 2 then 31
     else if 8 = 3 then if leap_year y then 60 else 59
     else if 8 = 4 then if leap_year y then 91 else 90
     else if 8 = 5 then if leap_year y then 121 else 120
     else if 8 = 6 then if leap_year y then 152 else 151
     else if 8 = 7 then if leap_year y then 182 else 181
     else if leap_year y then 213
     else 212) +
    (if 8 = 1 then if leap_year y then 4 else 3
     else if 8 = 2 then if leap_year y then 29 else 28
     else if 8 = 3 then 7
     else if 8 = 4 then 4
     else if 8 = 5 then 9
     else if 8 = 6 then 6
     else if 8 = 7 then 11
     else 8)) +
    5) MOD
    7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 9
    ==> ((cumulative_days y +
    (if 9 <= 1 then 0
     else if 9 = 2 then 31
     else if 9 = 3 then if leap_year y then 60 else 59
     else if 9 = 4 then if leap_year y then 91 else 90
     else if 9 = 5 then if leap_year y then 121 else 120
     else if 9 = 6 then if leap_year y then 152 else 151
     else if 9 = 7 then if leap_year y then 182 else 181
     else if 9 = 8 then if leap_year y then 213 else 212
     else if leap_year y then 244
     else 243) +
    (if 9 = 1 then if leap_year y then 4 else 3
     else if 9 = 2 then if leap_year y then 29 else 28
     else if 9 = 3 then 7
     else if 9 = 4 then 4
     else if 9 = 5 then 9
     else if 9 = 6 then 6
     else if 9 = 7 then 11
     else if 9 = 8 then 8
     else 5)) +
    5) MOD
    7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 10
    ==> ((cumulative_days y +
    (if 10 <= 1 then 0
     else if 10 = 2 then 31
     else if 10 = 3 then if leap_year y then 60 else 59
     else if 10 = 4 then if leap_year y then 91 else 90
     else if 10 = 5 then if leap_year y then 121 else 120
     else if 10 = 6 then if leap_year y then 152 else 151
     else if 10 = 7 then if leap_year y then 182 else 181
     else if 10 = 8 then if leap_year y then 213 else 212
     else if 10 = 9 then if leap_year y then 244 else 243
     else if leap_year y then 274
     else 273) +
    (if 10 = 1 then if leap_year y then 4 else 3
     else if 10 = 2 then if leap_year y then 29 else 28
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
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 11
    ==> ((cumulative_days y +
    (if 11 <= 1 then 0
     else if 11 = 2 then 31
     else if 11 = 3 then if leap_year y then 60 else 59
     else if 11 = 4 then if leap_year y then 91 else 90
     else if 11 = 5 then if leap_year y then 121 else 120
     else if 11 = 6 then if leap_year y then 152 else 151
     else if 11 = 7 then if leap_year y then 182 else 181
     else if 11 = 8 then if leap_year y then 213 else 212
     else if 11 = 9 then if leap_year y then 244 else 243
     else if 11 = 10 then if leap_year y then 274 else 273
     else if leap_year y then 305
     else 304) +
    (if 11 = 1 then if leap_year y then 4 else 3
     else if 11 = 2 then if leap_year y then 29 else 28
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
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 12
    ==> ((cumulative_days y +
    (if 12 <= 1 then 0
     else if 12 = 2 then 31
     else if 12 = 3 then if leap_year y then 60 else 59
     else if 12 = 4 then if leap_year y then 91 else 90
     else if 12 = 5 then if leap_year y then 121 else 120
     else if 12 = 6 then if leap_year y then 152 else 151
     else if 12 = 7 then if leap_year y then 182 else 181
     else if 12 = 8 then if leap_year y then 213 else 212
     else if 12 = 9 then if leap_year y then 244 else 243
     else if 12 = 10 then if leap_year y then 274 else 273
     else if 12 = 11 then if leap_year y then 305 else 304
     else if leap_year y then 335
     else 334) +
    (if 12 = 1 then if leap_year y then 4 else 3
     else if 12 = 2 then if leap_year y then 29 else 28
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
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) [18]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),17;
    (1 <= 0
    ==> ((cumulative_days y + cumdays_before y 0 + doomsday_date y 0) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 1
    ==> ((cumulative_days y + cumdays_before y 1 + doomsday_date y 1) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 2
    ==> ((cumulative_days y + cumdays_before y 2 + doomsday_date y 2) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 3
    ==> ((cumulative_days y + cumdays_before y 3 + doomsday_date y 3) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 4
    ==> ((cumulative_days y + cumdays_before y 4 + doomsday_date y 4) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 5
    ==> ((cumulative_days y + cumdays_before y 5 + doomsday_date y 5) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 6
    ==> ((cumulative_days y + cumdays_before y 6 + doomsday_date y 6) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 7
    ==> ((cumulative_days y + cumdays_before y 7 + doomsday_date y 7) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 8
    ==> ((cumulative_days y + cumdays_before y 8 + doomsday_date y 8) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 9
    ==> ((cumulative_days y + cumdays_before y 9 + doomsday_date y 9) + 5) MOD 7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 10
    ==> ((cumulative_days y + cumdays_before y 10 + doomsday_date y 10) + 5) MOD
    7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 11
    ==> ((cumulative_days y + cumdays_before y 11 + doomsday_date y 11) + 5) MOD
    7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) /\
    (1 <= 12
    ==> ((cumulative_days y + cumdays_before y 12 + doomsday_date y 12) + 5) MOD
    7 =
    (cumulative_days y + (if leap_year y then 2 else 1)) MOD 7) [19]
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
  ("@binding:Examples/doomsday.ml:257:4:DOOMSDAY_SAME_WEEKDAY:0", {miz|forall y m1 m2.
    1 <= m1 /\ m1 <= 12 /\ 1 <= m2 /\ m2 <= 12
    ==> day_of_week y m1 (doomsday_date y m1) =
        day_of_week y m2 (doomsday_date y m2) by MESON_TAC [YEAR_DOOMSDAY_EQ_DOW];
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
  ("@binding:Examples/doomsday.ml:276:4:CUMULATIVE_DAYS_SUC:0", {miz|forall y. cumulative_days (SUC y) = cumulative_days y + days_in_year y by REWRITE_TAC [cumulative_days];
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
  ("@binding:Examples/doomsday.ml:293:4:LEAP_YEAR_IN_CENTURY:0", {miz|forall c t.
    0 < t /\ t < 100 ==> (leap_year (100 * c + t) <=> t MOD 4 = 0)
proof
  let c t be num;
  assume 0 < t /\ t < 100 [hyp];
  4 divides 400 /\ 4 divides 100 [sufficient6] by (REWRITE_TAC [DIVIDES_MOD] THEN ARITH_TAC), hyp;
  400 divides 100 * c + t ==> 4 divides t [sufficient5] by MATCH_MP_TAC
    (NUMBER_RULE
       `f divides fh /\ f divides h ==> fh divides h * c + t ==> f divides t`), sufficient6;
  (100 * c + t) MOD 400 = 0 ==> t MOD 4 = 0 [sufficient4] by REWRITE_TAC [GSYM DIVIDES_MOD], sufficient5;
  t MOD 4 = 0 \/ (4 * 25 * c + t) MOD 400 = 0 <=> t MOD 4 = 0 [sufficient3] by REWRITE_TAC
    [MULT_ASSOC; ARITH; TAUT `(p \/ q <=> p) <=> q ==> p`], sufficient4;
  (100 * c + t) MOD 4 = 0 \/ (100 * c + t) MOD 400 = 0 <=> t MOD 4 = 0 [sufficient2] by REWRITE_TAC [ARITH_RULE `100 * c = 4 * (25 * c)`; MOD_MULT_ADD], sufficient3;
  (100 * c + t) MOD 4 = 0 /\ ~((100 * c + t) MOD 100 = 0) \/
  (100 * c + t) MOD 400 = 0 <=>
  t MOD 4 = 0 [sufficient] by ASM_SIMP_TAC [MOD_MULT_ADD; LE_1; MOD_LT], hyp, sufficient2;
qed by REWRITE_TAC [LEAP_YEAR_MOD], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Recurrence for year_doomsday                                              *)
(* ------------------------------------------------------------------------- *)

let YEAR_DOOMSDAY_STEP = Miz3_inline.prove
 (`!y. year_doomsday(SUC y) =
       (year_doomsday y + (if leap_year(SUC y) then 2 else 1)) MOD 7`,
  ("@binding:Examples/doomsday.ml:307:4:YEAR_DOOMSDAY_STEP:0", {miz|!y.
    year_doomsday (SUC y) =
    (year_doomsday y + (if leap_year (SUC y) then 2 else 1)) MOD 7 [1]
proof
  let y be num;
  leap_year y
  ==> ((cumulative_days y + 366) +
       (if leap_year (SUC y) then 2 else 1)) MOD
      7 =
      ((cumulative_days y + (if T then 2 else 1)) +
       (if leap_year (SUC y) then 2 else 1)) MOD
      7 [2]
  proof
    assume leap_year y [3];
    366 MOD 7 = 2 MOD 7 [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUM_REDUCE_CONV),3;
    ((if leap_year (SUC y) then 2 else 1) + cumulative_days y + 366) MOD 7 =
    ((if leap_year (SUC y) then 2 else 1) + cumulative_days y + 2) MOD 7 [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (MATCH_MP_TAC MOD_ADD_EQ_COMPAT)),3,4;
    ((cumulative_days y + 366) + (if leap_year (SUC y) then 2 else 1)) MOD 7 =
    ((cumulative_days y + 2) + (if leap_year (SUC y) then 2 else 1)) MOD 7 [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),3,6;
  ~leap_year y
  ==> ((cumulative_days y + 365) +
       (if leap_year (SUC y) then 2 else 1)) MOD
      7 =
      ((cumulative_days y + (if F then 2 else 1)) +
       (if leap_year (SUC y) then 2 else 1)) MOD
      7 [7]
  proof
    assume ~leap_year y [8];
    365 MOD 7 = 1 MOD 7 [9]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUM_REDUCE_CONV),8;
    ((if leap_year (SUC y) then 2 else 1) + cumulative_days y + 365) MOD 7 =
    ((if leap_year (SUC y) then 2 else 1) + cumulative_days y + 1) MOD 7 [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (MATCH_MP_TAC MOD_ADD_EQ_COMPAT)),8,9;
    ((cumulative_days y + 365) + (if leap_year (SUC y) then 2 else 1)) MOD 7 =
    ((cumulative_days y + 1) + (if leap_year (SUC y) then 2 else 1)) MOD 7 [11]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),8,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),8,11;
  ((cumulative_days y + (if leap_year y then 366 else 365)) +
   (if leap_year (SUC y) then 2 else 1)) MOD
  7 =
  ((cumulative_days y + (if leap_year y then 2 else 1)) +
   (if leap_year (SUC y) then 2 else 1)) MOD
  7 [12] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,7;
  ((cumulative_days y + (if leap_year y then 366 else 365)) +
   (if leap_year (SUC y) then 2 else 1)) MOD
  7 =
  ((cumulative_days y + (if leap_year y then 2 else 1)) MOD 7 +
   (if leap_year (SUC y) then 2 else 1)) MOD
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
  ("@binding:Examples/doomsday.ml:323:4:DOOMSDAY_STEP:0", {miz|!c t. (t < 99
==> doomsday (100 * c + SUC t) =
    (doomsday (100 * c + t) + (if SUC t MOD 4 = 0 then 2 else 1)) MOD 7)
proof
  let c t be num;
  assume t < 99 [hyp];
  SUC t < 100 /\ t < 100 [first] by ASM_ARITH_TAC, hyp;
  now [second]
    assume SUC t < 100 [hyp2];
    assume t < 100 [hyp3];
    thus ((5 * ((100 * c + SUC t) DIV 100) MOD 4 + 2) MOD 7 +
     (100 * c + SUC t) MOD 100 +
     ((100 * c + SUC t) MOD 100) DIV 4) MOD
    7 =
    (((5 * ((100 * c + t) DIV 100) MOD 4 + 2) MOD 7 +
      (100 * c + t) MOD 100 +
      ((100 * c + t) MOD 100) DIV 4) MOD
     7 +
     (if SUC t MOD 4 = 0 then 2 else 1)) MOD
    7
    proof
      (MOD) (SUC ((5 * c MOD 4 + 2) + t + SUC t DIV 4)) =
      (MOD)
      (((5 * c MOD 4 + 2) + t + t DIV 4) +
       (if SUC t MOD 4 = 0 then 2 else 1)) [sufficient4] by (AP_TERM_TAC THEN ARITH_TAC), hyp, hyp2, hyp3;
      SUC ((5 * c MOD 4 + 2) + t + SUC t DIV 4) MOD 7 =
      (((5 * c MOD 4 + 2) + t + t DIV 4) +
       (if SUC t MOD 4 = 0 then 2 else 1)) MOD
      7 [sufficient3] by AP_THM_TAC, hyp, hyp2, hyp3, sufficient4;
      SUC ((5 * c MOD 4 + 2) MOD 7 + t + SUC t DIV 4) MOD 7 =
      (((5 * c MOD 4 + 2) MOD 7 + t + t DIV 4) MOD 7 +
       (if SUC t MOD 4 = 0 then 2 else 1)) MOD
      7 [sufficient2] by CONV_TAC MOD_DOWN_CONV, hyp, hyp2, hyp3, sufficient3;
    qed by ASM_SIMP_TAC
      [DIV_MULT_ADD;
      MOD_MULT_ADD;
      ARITH_RULE `~(100 = 0)`;
      DIV_LT;
      MOD_LT;
      ADD_CLAUSES], hyp, hyp2, hyp3, sufficient2;
  end;
  ((5 * ((100 * c + SUC t) DIV 100) MOD 4 + 2) MOD 7 +
   (100 * c + SUC t) MOD 100 +
   ((100 * c + SUC t) MOD 100) DIV 4) MOD
  7 =
  (((5 * ((100 * c + t) DIV 100) MOD 4 + 2) MOD 7 +
    (100 * c + t) MOD 100 +
    ((100 * c + t) MOD 100) DIV 4) MOD
   7 +
   (if SUC t MOD 4 = 0 then 2 else 1)) MOD
  7 [sufficient] by SUBGOAL_THEN `SUC t < 100 /\ t < 100` STRIP_ASSUME_TAC, hyp, first, second;
qed by REWRITE_TAC [doomsday; century_anchor], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Within a century: if the base case matches, the entire century matches    *)
(* ------------------------------------------------------------------------- *)

let WITHIN_CENTURY = Miz3_inline.prove
 (`!c. year_doomsday(100 * c) = doomsday(100 * c) ==>
       !t. t < 100 ==> year_doomsday(100 * c + t) = doomsday(100 * c + t)`,
  ("@binding:Examples/doomsday.ml:340:4:WITHIN_CENTURY:0", {miz|!c. (year_doomsday (100 * c) = doomsday (100 * c)
==> (forall t.
         t < 100
         ==> year_doomsday (100 * c + t) = doomsday (100 * c + t)))
proof
  let c be num;
  assume year_doomsday (100 * c) = doomsday (100 * c) [hyp];
  0 < 100 ==> year_doomsday (100 * c + 0) = doomsday (100 * c + 0) [base] by (REWRITE_TAC [ADD_CLAUSES] THEN ASM_REWRITE_TAC []), hyp;
  now [step]
    let t be num;
    assume t < 100 ==> year_doomsday (100 * c + t) = doomsday (100 * c + t) [hyp2];
    thus SUC t < 100
    ==> year_doomsday (100 * c + SUC t) = doomsday (100 * c + SUC t)
    proof
      assume SUC t < 100 [hyp3];
      year_doomsday (100 * c + t) = doomsday (100 * c + t) [fact]
      proof
        t < 100 [sufficient7] by ASM_ARITH_TAC, hyp3;
      qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, hyp2, hyp3, sufficient7;
      100 * c + SUC t = SUC (100 * c + t) [first] by ARITH_TAC, hyp, hyp2, hyp3, fact;
      year_doomsday (SUC (100 * c + t)) = doomsday (SUC (100 * c + t)) [second]
      proof
        SUC (100 * c + t) = 100 * c + SUC t [first2] by ARITH_TAC, hyp, hyp2, hyp3, fact;
        (doomsday (100 * c + t) +
         (if leap_year (100 * c + SUC t) then 2 else 1)) MOD
        7 =
        doomsday (100 * c + SUC t) [second2]
        proof
          t < 99 [fact2] by ASM_ARITH_TAC, hyp3;
          0 < SUC t /\ SUC t < 100 [first3] by ASM_ARITH_TAC, fact2;
          (leap_year (100 * c + SUC t) <=> SUC t MOD 4 = 0)
          ==> (if leap_year (100 * c + SUC t) then 2 else 1) =
              (if SUC t MOD 4 = 0 then 2 else 1) [second3]
          proof
            assume leap_year (100 * c + SUC t) <=> SUC t MOD 4 = 0 [hyp4];
          qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, fact, fact2, hyp4;
          (0 < SUC t /\ SUC t < 100
           ==> (leap_year (100 * c + SUC t) <=> SUC t MOD 4 = 0))
          ==> (if leap_year (100 * c + SUC t) then 2 else 1) =
              (if SUC t MOD 4 = 0 then 2 else 1) [sufficient6] by ANTS_TAC, hyp, hyp2, hyp3, fact, fact2, first3, second3;
          (if leap_year (100 * c + SUC t) then 2 else 1) =
          (if SUC t MOD 4 = 0 then 2 else 1) [sufficient5] by MP_TAC (SPECL [`c:num`; `SUC t`] LEAP_YEAR_IN_CENTURY), hyp, hyp2, hyp3, fact, fact2, sufficient6;
          doomsday (100 * c + t) + (if leap_year (100 * c + SUC t) then 2 else 1) =
          doomsday (100 * c + t) + (if SUC t MOD 4 = 0 then 2 else 1) [sufficient4] by AP_TERM_TAC, sufficient5;
          (MOD)
          (doomsday (100 * c + t) +
           (if leap_year (100 * c + SUC t) then 2 else 1)) =
          (MOD) (doomsday (100 * c + t) + (if SUC t MOD 4 = 0 then 2 else 1)) [sufficient3] by AP_TERM_TAC, sufficient4;
          (doomsday (100 * c + t) +
           (if leap_year (100 * c + SUC t) then 2 else 1)) MOD
          7 =
          (doomsday (100 * c + t) + (if SUC t MOD 4 = 0 then 2 else 1)) MOD 7 [sufficient2] by AP_THM_TAC, hyp, hyp2, hyp3, fact, fact2, sufficient3;
        qed by ASM_SIMP_TAC [DOOMSDAY_STEP], hyp, hyp2, hyp3, fact, fact2, sufficient2;
        (doomsday (100 * c + t) +
         (if leap_year (SUC (100 * c + t)) then 2 else 1)) MOD
        7 =
        doomsday (SUC (100 * c + t)) [sufficient] by SUBGOAL_THEN `SUC(100 * c + t) = 100 * c + SUC t` SUBST1_TAC, hyp, hyp2, hyp3, fact, first2, second2;
      qed by ASM_REWRITE_TAC [YEAR_DOOMSDAY_STEP], hyp, hyp2, hyp3, fact, sufficient;
    qed by SUBGOAL_THEN `100 * c + SUC t = SUC(100 * c + t)` SUBST1_TAC, hyp, hyp2, hyp3, fact, first, second;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Century base cases: computed iteratively using the recurrence             *)
(* ------------------------------------------------------------------------- *)

let YEAR_DOOMSDAY_0 = Miz3_inline.prove
 (`year_doomsday 0 = 2`,
  ("@binding:Examples/doomsday.ml:364:4:YEAR_DOOMSDAY_0:0", {miz|year_doomsday 0 = 2 by (REWRITE_TAC [year_doomsday; cumulative_days; LEAP_YEAR_MOD] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let DOOMSDAY_0 = Miz3_inline.prove
 (`doomsday 0 = 2`,
  ("@binding:Examples/doomsday.ml:369:4:DOOMSDAY_0:0", {miz|doomsday 0 = 2 by (REWRITE_TAC [doomsday; century_anchor] THEN CONV_TAC NUM_REDUCE_CONV);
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

let YEAR_DOOMSDAY_100 = (Miz3_inline.theorem "@binding:Examples/doomsday.ml:389:4:YEAR_DOOMSDAY_100:0" {miz|year_doomsday 100 = 0 [1] by ACCEPT_TAC (compute_year_doomsday 100);
|miz});;
let YEAR_DOOMSDAY_200 = (Miz3_inline.theorem "@binding:Examples/doomsday.ml:390:4:YEAR_DOOMSDAY_200:0" {miz|year_doomsday 200 = 5 [1] by ACCEPT_TAC (compute_year_doomsday 200);
|miz});;
let YEAR_DOOMSDAY_300 = (Miz3_inline.theorem "@binding:Examples/doomsday.ml:391:4:YEAR_DOOMSDAY_300:0" {miz|year_doomsday 300 = 3 [1] by ACCEPT_TAC (compute_year_doomsday 300);
|miz});;
let YEAR_DOOMSDAY_400 = (Miz3_inline.theorem "@binding:Examples/doomsday.ml:392:4:YEAR_DOOMSDAY_400:0" {miz|year_doomsday 400 = 2 [1] by ACCEPT_TAC (compute_year_doomsday 400);
|miz});;

(* Doomsday algorithm values at century boundaries *)
let DOOMSDAY_100 = Miz3_inline.prove(`doomsday 100 = 0`,
  ("@binding:Examples/doomsday.ml:395:4:DOOMSDAY_100:0", {miz|doomsday 100 = 0 by (REWRITE_TAC [doomsday; century_anchor] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;
let DOOMSDAY_200 = Miz3_inline.prove(`doomsday 200 = 5`,
  ("@binding:Examples/doomsday.ml:397:4:DOOMSDAY_200:0", {miz|doomsday 200 = 5 by (REWRITE_TAC [doomsday; century_anchor] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;
let DOOMSDAY_300 = Miz3_inline.prove(`doomsday 300 = 3`,
  ("@binding:Examples/doomsday.ml:399:4:DOOMSDAY_300:0", {miz|doomsday 300 = 3 by (REWRITE_TAC [doomsday; century_anchor] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* 400-year periodicity for both doomsday and year_doomsday                  *)
(* ------------------------------------------------------------------------- *)

let LEAP_YEAR_400_PERIOD = Miz3_inline.prove
 (`!y. leap_year(y + 400) <=> leap_year y`,
  ("@binding:Examples/doomsday.ml:406:4:LEAP_YEAR_400_PERIOD:0", {miz|forall y. leap_year (y + 400) <=> leap_year y
proof
  let y be num;
  y MOD 4 = 0 /\ ~(y MOD 100 = 0) \/ (y + 4 * 100) MOD 400 = 0 <=>
  y MOD 4 = 0 /\ ~(y MOD 100 = 0) \/ y MOD 400 = 0 [sufficient2] by REWRITE_TAC [ARITH_RULE `4 * 100 = 400 * 1`; MOD_MULT_ADD];
  (y + 400) MOD 4 = 0 /\ ~((y + 400) MOD 100 = 0) \/
  (y + 400) MOD 400 = 0 <=>
  y MOD 4 = 0 /\ ~(y MOD 100 = 0) \/ y MOD 400 = 0 [sufficient] by REWRITE_TAC [ARITH_RULE `y + 400 = y + 4 * 100`; MOD_MULT_ADD], sufficient2;
qed by REWRITE_TAC [LEAP_YEAR_MOD], sufficient;
|miz}));;

let DOOMSDAY_400_PERIOD = Miz3_inline.prove
 (`!y. doomsday(y + 400) = doomsday y`,
  ("@binding:Examples/doomsday.ml:412:4:DOOMSDAY_400_PERIOD:0", {miz|forall y. doomsday (y + 400) = doomsday y
proof
  let y be num;
  ((5 * (4 + y DIV 100) MOD 4 + 2) MOD 7 + y MOD 100 + (y MOD 100) DIV 4) MOD
  7 =
  ((5 * (y DIV 100) MOD 4 + 2) MOD 7 + y MOD 100 + (y MOD 100) DIV 4) MOD
  7 [sufficient3] by REWRITE_TAC [ARITH_RULE `4 + y = 4 * 1 + y`; MOD_MULT_ADD];
  ((5 * ((100 * 4 + y) DIV 100) MOD 4 + 2) MOD 7 +
   y MOD 100 +
   (y MOD 100) DIV 4) MOD
  7 =
  ((5 * (y DIV 100) MOD 4 + 2) MOD 7 + y MOD 100 + (y MOD 100) DIV 4) MOD
  7 [sufficient2] by SIMP_TAC [DIV_MULT_ADD; ARITH_RULE `~(100 = 0)`], sufficient3;
  ((5 * ((y + 400) DIV 100) MOD 4 + 2) MOD 7 +
   (y + 400) MOD 100 +
   ((y + 400) MOD 100) DIV 4) MOD
  7 =
  ((5 * (y DIV 100) MOD 4 + 2) MOD 7 + y MOD 100 + (y MOD 100) DIV 4) MOD
  7 [sufficient] by REWRITE_TAC [ARITH_RULE `y + 400 = 100 * 4 + y`; MOD_MULT_ADD], sufficient2;
qed by REWRITE_TAC [doomsday; century_anchor], sufficient;
|miz}));;

let YEAR_DOOMSDAY_400_PERIOD = Miz3_inline.prove
 (`!y. year_doomsday(y + 400) = year_doomsday y`,
  ("@binding:Examples/doomsday.ml:419:4:YEAR_DOOMSDAY_400_PERIOD:0", {miz|forall y. year_doomsday (y + 400) = year_doomsday y
proof
  year_doomsday (0 + 400) = year_doomsday 0 [base] by REWRITE_TAC [ADD_CLAUSES; YEAR_DOOMSDAY_400; YEAR_DOOMSDAY_0];
  now [step]
    let y be num;
    assume year_doomsday (y + 400) = year_doomsday y [hyp];
    thus year_doomsday (SUC y + 400) = year_doomsday (SUC y)
    proof
      leap_year (SUC (y + 400)) <=> leap_year (SUC y) [first] by REWRITE_TAC [ARITH_RULE `SUC(y + 400) = SUC y + 400`; LEAP_YEAR_400_PERIOD];
      (year_doomsday (y + 400) + (if leap_year (SUC y) then 2 else 1)) MOD 7 =
      (year_doomsday y + (if leap_year (SUC y) then 2 else 1)) MOD 7 [second] by ASM_REWRITE_TAC [], hyp;
      (year_doomsday (y + 400) +
       (if leap_year (SUC (y + 400)) then 2 else 1)) MOD
      7 =
      (year_doomsday y + (if leap_year (SUC y) then 2 else 1)) MOD 7 [sufficient2] by SUBGOAL_THEN `leap_year(SUC(y + 400)) <=> leap_year(SUC y)`
        SUBST1_TAC, hyp, first, second;
      year_doomsday (SUC (y + 400)) = year_doomsday (SUC y) [sufficient] by REWRITE_TAC [YEAR_DOOMSDAY_STEP], sufficient2;
    qed by REWRITE_TAC [ARITH_RULE `SUC y + 400 = SUC(y + 400)`], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Century base case for all c: year_doomsday(100*c) = doomsday(100*c)       *)
(* ------------------------------------------------------------------------- *)

let CENTURY_BASE_ALL = Miz3_inline.prove
 (`!c. year_doomsday(100 * c) = doomsday(100 * c)`,
  ("@binding:Examples/doomsday.ml:434:4:CENTURY_BASE_ALL:0", {miz|forall c. year_doomsday (100 * c) = doomsday (100 * c)
proof
  let c be num;
  ~(4 = 0) [first] by ARITH_TAC;
  c = c DIV 4 * 4 + c MOD 4 /\ c MOD 4 < 4
  ==> year_doomsday (100 * c) = doomsday (100 * c) [second]
  proof
    set q = c DIV 4 [definition];
    c DIV 4 = q [fold] by SYM, definition;
    c = q * 4 + c MOD 4 /\ c MOD 4 < 4
    ==> year_doomsday (100 * c) = doomsday (100 * c) [result2]
    proof
      set r = c MOD 4 [definition2];
      c MOD 4 = r [fold2] by SYM, definition2;
      c = q * 4 + r /\ r < 4 ==> year_doomsday (100 * c) = doomsday (100 * c) [result]
      proof
        assume c = q * 4 + r /\ r < 4 [hyp];
        100 * c = 400 * q + 100 * r [first2] by (ASM_REWRITE_TAC [] THEN ARITH_TAC), fold, fold2, hyp;
        year_doomsday (400 * q + 100 * r) = doomsday (400 * q + 100 * r) [second2]
        proof
          r < 4
          ==> year_doomsday (400 * q + 100 * r) = doomsday (400 * q + 100 * r) [second3]
          proof
            forall r.
                r < 4
                ==> year_doomsday (400 * 0 + 100 * r) =
                    doomsday (400 * 0 + 100 * r) [base]
            proof
              year_doomsday 0 = doomsday 0 /\
              year_doomsday 100 = doomsday 100 /\
              year_doomsday 200 = doomsday 200 /\
              year_doomsday 300 = doomsday 300 [sufficient6] by REWRITE_TAC
                [YEAR_DOOMSDAY_0;
                YEAR_DOOMSDAY_100;
                YEAR_DOOMSDAY_200;
                YEAR_DOOMSDAY_300;
                DOOMSDAY_0;
                DOOMSDAY_100;
                DOOMSDAY_200;
                DOOMSDAY_300];
              year_doomsday (100 * 0) = doomsday (100 * 0) /\
              year_doomsday (100 * 1) = doomsday (100 * 1) /\
              year_doomsday (100 * 2) = doomsday (100 * 2) /\
              year_doomsday (100 * 3) = doomsday (100 * 3) [sufficient5] by CONV_TAC NUM_REDUCE_CONV, fold, fold2, hyp, sufficient6;
              forall r. r < 4 ==> year_doomsday (100 * r) = doomsday (100 * r) [sufficient4] by CONV_TAC EXPAND_CASES_CONV, fold, fold2, hyp, sufficient5;
            qed by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES], sufficient4;
            now [step]
              let q' be num;
              assume forall r.
                  r < 4
                  ==> year_doomsday (400 * q' + 100 * r) =
                      doomsday (400 * q' + 100 * r) [hyp2];
              thus forall r.
                  r < 4
                  ==> year_doomsday (400 * SUC q' + 100 * r) =
                      doomsday (400 * SUC q' + 100 * r)
              proof
                now [sufficient7]
                  let r' be num;
                  assume r' < 4 [hyp3];
                  thus year_doomsday (400 * SUC q' + 100 * r') =
                  doomsday (400 * SUC q' + 100 * r')
                  proof
                    year_doomsday (400 * q' + 100 * r') = doomsday (400 * q' + 100 * r') [sufficient9] by FIRST_X_ASSUM MATCH_MP_TAC, fold, fold2, hyp, hyp2, hyp3;
                    year_doomsday ((400 * q' + 100 * r') + 400) =
                    doomsday ((400 * q' + 100 * r') + 400) [sufficient8] by REWRITE_TAC [YEAR_DOOMSDAY_400_PERIOD; DOOMSDAY_400_PERIOD], sufficient9;
                  qed by REWRITE_TAC [ARITH_RULE `400 * SUC q + x = (400 * q + x) + 400`], sufficient8;
                end;
              qed by REPEAT STRIP_TAC, fold, fold2, hyp, hyp2, sufficient7;
            end;
            forall q r.
                r < 4
                ==> year_doomsday (400 * q + 100 * r) =
                    doomsday (400 * q + 100 * r) [sufficient3] by INDUCT_TAC, base, step;
            forall r.
                r < 4
                ==> year_doomsday (400 * q + 100 * r) =
                    doomsday (400 * q + 100 * r) [sufficient2] by SPEC_TAC (`q:num`, `q:num`), fold, fold2, hyp, sufficient3;
          qed by SPEC_TAC (`r:num`, `r:num`), fold, fold2, hyp, sufficient2;
        qed by SUBGOAL_THEN `r < 4` MP_TAC, fold, fold2, hyp, second3;
      qed by SUBGOAL_THEN `100 * c = 400 * q + 100 * r` SUBST1_TAC, fold, fold2, hyp, first2, second2;
    qed by SUBS, definition2, result;
  qed by SUBS, definition, result2;
  (~(4 = 0) ==> c = c DIV 4 * 4 + c MOD 4 /\ c MOD 4 < 4)
  ==> year_doomsday (100 * c) = doomsday (100 * c) [sufficient] by ANTS_TAC, first, second;
qed by MP_TAC (SPECL [`c:num`; `4`] DIVISION), sufficient;
|miz}));;

(* ========================================================================= *)
(* THE MAIN THEOREM: year_doomsday y = doomsday y for all y                  *)
(* ========================================================================= *)

let YEAR_DOOMSDAY_EQ_DOOMSDAY = Miz3_inline.prove
 (`!y. year_doomsday y = doomsday y`,
  ("@binding:Examples/doomsday.ml:460:4:YEAR_DOOMSDAY_EQ_DOOMSDAY:0", {miz|forall y. year_doomsday y = doomsday y
proof
  let y be num;
  ~(100 = 0) [first] by ARITH_TAC;
  y = y DIV 100 * 100 + y MOD 100 /\ y MOD 100 < 100
  ==> year_doomsday y = doomsday y [second]
  proof
    set c = y DIV 100 [definition];
    y DIV 100 = c [fold] by SYM, definition;
    y = c * 100 + y MOD 100 /\ y MOD 100 < 100
    ==> year_doomsday y = doomsday y [result2]
    proof
      set t = y MOD 100 [definition2];
      y MOD 100 = t [fold2] by SYM, definition2;
      y = c * 100 + t /\ t < 100 ==> year_doomsday y = doomsday y [result]
      proof
        assume y = c * 100 + t /\ t < 100 [hyp];
        y = 100 * c + t [first2] by ASM_ARITH_TAC, hyp;
        year_doomsday (100 * c + t) = doomsday (100 * c + t) [second2]
        proof
          (forall t.
               t < 100 ==> year_doomsday (100 * c + t) = doomsday (100 * c + t))
          ==> year_doomsday (100 * c + t) = doomsday (100 * c + t) [sufficient3] by (DISCH_THEN ((o) MP_TAC (SPEC `t:num`)) THEN ASM_REWRITE_TAC []), fold, fold2, hyp;
          (year_doomsday (100 * c) = doomsday (100 * c)
           ==> (forall t.
                    t < 100
                    ==> year_doomsday (100 * c + t) = doomsday (100 * c + t)))
          ==> year_doomsday (100 * c + t) = doomsday (100 * c + t) [sufficient2] by DISCH_THEN
            (fun th -> MP_TAC (MP th (SPEC `c:num` CENTURY_BASE_ALL))), fold, fold2, hyp, sufficient3;
        qed by MP_TAC (SPEC `c:num` WITHIN_CENTURY), fold, fold2, hyp, sufficient2;
      qed by SUBGOAL_THEN `y = 100 * c + t` SUBST1_TAC, fold, fold2, hyp, first2, second2;
    qed by SUBS, definition2, result;
  qed by SUBS, definition, result2;
  (~(100 = 0) ==> y = y DIV 100 * 100 + y MOD 100 /\ y MOD 100 < 100)
  ==> year_doomsday y = doomsday y [sufficient] by ANTS_TAC, first, second;
qed by MP_TAC (SPECL [`y:num`; `100`] DIVISION), sufficient;
|miz}));;

(* ========================================================================= *)
(* DOOMSDAY_CORRECT: The Doomsday algorithm gives the correct day of week    *)
(* for the doomsday date in every month of every year.                       *)
(* ========================================================================= *)

let DOOMSDAY_CORRECT = Miz3_inline.prove
 (`!y m. 1 <= m /\ m <= 12 ==>
         day_of_week y m (doomsday_date y m) = doomsday y`,
  ("@binding:Examples/doomsday.ml:478:4:DOOMSDAY_CORRECT:0", {miz|!y m. (1 <= m /\ m <= 12 ==> day_of_week y m (doomsday_date y m) = doomsday y)
proof
  let y m be num;
  assume 1 <= m /\ m <= 12 [hyp];
qed by (MP_TAC (SPECL [`y:num`; `m:num`] YEAR_DOOMSDAY_EQ_DOW) THEN ASM_REWRITE_TAC [YEAR_DOOMSDAY_EQ_DOOMSDAY]), hyp;
|miz}));;

(* ========================================================================= *)
(* Part 6: Corollaries and applications                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Day-of-week shift: adding days shifts the weekday                         *)
(* ------------------------------------------------------------------------- *)

let DOW_SHIFT = Miz3_inline.prove
 (`!y m d1 d2. day_of_week y m (d1 + d2) = (day_of_week y m d1 + d2) MOD 7`,
  ("@binding:Examples/doomsday.ml:493:4:DOW_SHIFT:0", {miz|forall y m d1 d2.
    day_of_week y m (d1 + d2) = (day_of_week y m d1 + d2) MOD 7
proof
  let y m d1 d2 be num;
  (MOD) ((cumulative_days y + cumdays_before y m + d1 + d2) + 5) =
  (MOD) (((cumulative_days y + cumdays_before y m + d1) + 5) + d2) [sufficient3] by (AP_TERM_TAC THEN ARITH_TAC);
  ((cumulative_days y + cumdays_before y m + d1 + d2) + 5) MOD 7 =
  (((cumulative_days y + cumdays_before y m + d1) + 5) + d2) MOD 7 [sufficient2] by AP_THM_TAC, sufficient3;
  ((cumulative_days y + cumdays_before y m + d1 + d2) + 5) MOD 7 =
  (((cumulative_days y + cumdays_before y m + d1) + 5) MOD 7 + d2) MOD 7 [sufficient] by CONV_TAC MOD_DOWN_CONV, sufficient2;
qed by REWRITE_TAC [day_of_week; day_number; day_of_year], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Day-of-week from doomsday: for any date on or after the doomsday date     *)
(* ------------------------------------------------------------------------- *)

let DOW_FROM_DOOMSDAY = Miz3_inline.prove
 (`!y m d. 1 <= m /\ m <= 12 /\ doomsday_date y m <= d ==>
           day_of_week y m d = (doomsday y + d - doomsday_date y m) MOD 7`,
  ("@binding:Examples/doomsday.ml:504:4:DOW_FROM_DOOMSDAY:0", {miz|forall y m d.
    1 <= m /\ m <= 12 /\ doomsday_date y m <= d
    ==> day_of_week y m d = (doomsday y + d - doomsday_date y m) MOD 7
proof
  let y m d be num;
  assume 1 <= m /\ m <= 12 /\ doomsday_date y m <= d [hyp];
  d = doomsday_date y m + d - doomsday_date y m [first] by ASM_ARITH_TAC, hyp;
  day_of_week y m (doomsday_date y m + d - doomsday_date y m) =
  (doomsday y +
   (doomsday_date y m + d - doomsday_date y m) - doomsday_date y m) MOD
  7 [second]
  proof
    (MOD) (doomsday y + d - doomsday_date y m) =
    (MOD)
    (doomsday y +
     (doomsday_date y m + d - doomsday_date y m) - doomsday_date y m) [sufficient3] by (AP_TERM_TAC THEN ASM_ARITH_TAC), hyp;
    (doomsday y + d - doomsday_date y m) MOD 7 =
    (doomsday y +
     (doomsday_date y m + d - doomsday_date y m) - doomsday_date y m) MOD
    7 [sufficient2] by AP_THM_TAC, hyp, sufficient3;
    (day_of_week y m (doomsday_date y m) + d - doomsday_date y m) MOD 7 =
    (doomsday y +
     (doomsday_date y m + d - doomsday_date y m) - doomsday_date y m) MOD
    7 [sufficient] by ASM_SIMP_TAC [DOOMSDAY_CORRECT], hyp, sufficient2;
  qed by REWRITE_TAC [DOW_SHIFT], sufficient;
qed by SUBGOAL_THEN `d = doomsday_date y m + (d - doomsday_date y m)`
  SUBST1_TAC, hyp, first, second;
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

let CUMDAYS_400 = (Miz3_inline.theorem "@binding:Examples/doomsday.ml:534:4:CUMDAYS_400:0" {miz|cumulative_days 400 = 146097 [1] by ACCEPT_TAC (compute_cumdays 400);
|miz});;

let CUMULATIVE_DAYS_400_MOD7 = Miz3_inline.prove
 (`!y. cumulative_days(y + 400) MOD 7 = cumulative_days y MOD 7`,
  ("@binding:Examples/doomsday.ml:536:4:CUMULATIVE_DAYS_400_MOD7:0", {miz|!y. cumulative_days (y + 400) MOD 7 = cumulative_days y MOD 7 [1]
proof
  146097 MOD 7 = 0 MOD 7 [2] by CONV_TAC NUM_REDUCE_CONV;
  cumulative_days (0 + 400) MOD 7 = cumulative_days 0 MOD 7 [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ADD_CLAUSES; CUMDAYS_400; cumulative_days]),2;
  !y.
      cumulative_days (y + 400) MOD 7 = cumulative_days y MOD 7
      ==> cumulative_days (SUC y + 400) MOD 7 =
          cumulative_days (SUC y) MOD 7 [4]
  proof
    let y be num;
    assume cumulative_days (y + 400) MOD 7 = cumulative_days y MOD 7 [5];
    leap_year (y + 400) = leap_year y [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEAP_YEAR_400_PERIOD]),5;
    leap_year y
    ==> (cumulative_days (y + 400) + 366) MOD 7 = (cumulative_days y + 366) MOD 7 [7]
    proof
      assume leap_year y [8];
      (366 + cumulative_days (y + 400)) MOD 7 =
      (366 + cumulative_days y) MOD 7 [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MOD_ADD_EQ_COMPAT),5,8,5;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),5,8,9;
    ~leap_year y
    ==> (cumulative_days (y + 400) + 365) MOD 7 = (cumulative_days y + 365) MOD 7 [10]
    proof
      assume ~leap_year y [11];
      (365 + cumulative_days (y + 400)) MOD 7 =
      (365 + cumulative_days y) MOD 7 [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MOD_ADD_EQ_COMPAT),5,11,5;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),5,11,12;
    (cumulative_days (y + 400) + (if leap_year y then 366 else 365)) MOD 7 =
    (cumulative_days y + (if leap_year y then 366 else 365)) MOD 7 [13]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),5,7,10;
    (cumulative_days (y + 400) + (if leap_year (y + 400) then 366 else 365)) MOD
    7 =
    (cumulative_days y + (if leap_year y then 366 else 365)) MOD 7 [14] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "leap_year(y + 400) <=> leap_year y")
  (fun th -> REWRITE_TAC [th])),5,6,13;
    cumulative_days (SUC (y + 400)) MOD 7 = cumulative_days (SUC y) MOD 7 [15]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CUMULATIVE_DAYS_SUC; days_in_year]),5,14;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "SUC y + 400 = SUC(y + 400)")]),5,15;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* 400-year periodicity for the full day_of_week function                    *)
(* ------------------------------------------------------------------------- *)

let DAY_OF_WEEK_400_PERIOD = Miz3_inline.prove
 (`!y m d. day_of_week (y + 400) m d = day_of_week y m d`,
  ("@binding:Examples/doomsday.ml:556:4:DAY_OF_WEEK_400_PERIOD:0", {miz|forall y m d. day_of_week (y + 400) m d = day_of_week y m d
proof
  let y m d be num;
  cumdays_before (y + 400) m = cumdays_before y m [first] by REWRITE_TAC [cumdays_before; LEAP_YEAR_400_PERIOD];
  ((cumulative_days (y + 400) + cumdays_before y m + d) + 5) MOD 7 =
  ((cumulative_days y + cumdays_before y m + d) + 5) MOD 7 [second]
  proof
    cumulative_days (y + 400) MOD 7 = cumulative_days y MOD 7 [sufficient5] by REWRITE_TAC [CUMULATIVE_DAYS_400_MOD7];
    ((cumdays_before y m + d) + cumulative_days (y + 400)) MOD 7 =
    ((cumdays_before y m + d) + cumulative_days y) MOD 7 [sufficient4] by MATCH_MP_TAC MOD_ADD_EQ_COMPAT, sufficient5;
    (cumulative_days (y + 400) + cumdays_before y m + d) MOD 7 =
    (cumulative_days y + cumdays_before y m + d) MOD 7 [sufficient3] by ONCE_REWRITE_TAC [ADD_SYM], sufficient4;
    (5 + cumulative_days (y + 400) + cumdays_before y m + d) MOD 7 =
    (5 + cumulative_days y + cumdays_before y m + d) MOD 7 [sufficient2] by MATCH_MP_TAC MOD_ADD_EQ_COMPAT, sufficient3;
  qed by ONCE_REWRITE_TAC [ADD_SYM], sufficient2;
  ((cumulative_days (y + 400) + cumdays_before (y + 400) m + d) + 5) MOD
  7 =
  ((cumulative_days y + cumdays_before y m + d) + 5) MOD 7 [sufficient] by SUBGOAL_THEN `cumdays_before (y + 400) m = cumdays_before y m`
    SUBST1_TAC, first, second;
qed by REWRITE_TAC [day_of_week; day_number; day_of_year], sufficient;
|miz}));;

(* ========================================================================= *)
(* Part 7: Full doomsday algorithm for any date                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Day-of-week is periodic with period 7 in the day argument                 *)
(* ------------------------------------------------------------------------- *)

let DOW_PERIOD = Miz3_inline.prove
 (`!y m d k. day_of_week y m (d + 7 * k) = day_of_week y m d`,
  ("@binding:Examples/doomsday.ml:578:4:DOW_PERIOD:0", {miz|forall y m d k. day_of_week y m (d + 7 * k) = day_of_week y m d
proof
  let y m d k be num;
  (cumulative_days y + cumdays_before y m + d + 7 * k) MOD 7 =
  (cumulative_days y + cumdays_before y m + d) MOD 7 [sufficient3] by (ONCE_REWRITE_TAC
    [ARITH_RULE `c + b + d + 7 * k = 7 * k + (c + b + d)`] THEN REWRITE_TAC [MOD_MULT_ADD]);
  (5 + cumulative_days y + cumdays_before y m + d + 7 * k) MOD 7 =
  (5 + cumulative_days y + cumdays_before y m + d) MOD 7 [sufficient2] by MATCH_MP_TAC MOD_ADD_EQ_COMPAT, sufficient3;
  ((cumulative_days y + cumdays_before y m + d + 7 * k) + 5) MOD 7 =
  ((cumulative_days y + cumdays_before y m + d) + 5) MOD 7 [sufficient] by ONCE_REWRITE_TAC [ADD_SYM], sufficient2;
qed by REWRITE_TAC [day_of_week; day_number; day_of_year], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Doomsday date bounds: all doomsday dates are between 1 and 29             *)
(* ------------------------------------------------------------------------- *)

let DOOMSDAY_DATE_BOUND = Miz3_inline.prove
 (`!y m. 1 <= m /\ m <= 12 ==>
         1 <= doomsday_date y m /\ doomsday_date y m <= 29`,
  ("@binding:Examples/doomsday.ml:593:4:DOOMSDAY_DATE_BOUND:0", {miz|!y m. (1 <= m /\ m <= 12 ==> 1 <= doomsday_date y m /\ doomsday_date y m <= 29)
proof
  now [sufficient]
    let y be num;
    thus (1 <= 0 ==> 1 <= doomsday_date y 0 /\ doomsday_date y 0 <= 29) /\
    (1 <= 1 ==> 1 <= doomsday_date y 1 /\ doomsday_date y 1 <= 29) /\
    (1 <= 2 ==> 1 <= doomsday_date y 2 /\ doomsday_date y 2 <= 29) /\
    (1 <= 3 ==> 1 <= doomsday_date y 3 /\ doomsday_date y 3 <= 29) /\
    (1 <= 4 ==> 1 <= doomsday_date y 4 /\ doomsday_date y 4 <= 29) /\
    (1 <= 5 ==> 1 <= doomsday_date y 5 /\ doomsday_date y 5 <= 29) /\
    (1 <= 6 ==> 1 <= doomsday_date y 6 /\ doomsday_date y 6 <= 29) /\
    (1 <= 7 ==> 1 <= doomsday_date y 7 /\ doomsday_date y 7 <= 29) /\
    (1 <= 8 ==> 1 <= doomsday_date y 8 /\ doomsday_date y 8 <= 29) /\
    (1 <= 9 ==> 1 <= doomsday_date y 9 /\ doomsday_date y 9 <= 29) /\
    (1 <= 10 ==> 1 <= doomsday_date y 10 /\ doomsday_date y 10 <= 29) /\
    (1 <= 11 ==> 1 <= doomsday_date y 11 /\ doomsday_date y 11 <= 29) /\
    (1 <= 12 ==> 1 <= doomsday_date y 12 /\ doomsday_date y 12 <= 29) by (REWRITE_TAC [doomsday_date] THEN ARITH_TAC);
  end;
qed by MONTH_CASES_TAC, sufficient;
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
  ("@binding:Examples/doomsday.ml:620:4:DOOMSDAY_ALGORITHM_CORRECT:0", {miz|forall y m d.
    valid_date (y,m,d) ==> doomsday_algorithm y m d = day_of_week y m d
proof
  let y m d be num;
  assume valid_date (y,m,d) [hyp];
  day_of_week y m d = day_of_week y m (d + 35) [first] by (ONCE_REWRITE_TAC [ARITH_RULE `d + 35 = d + 7 * 5`] THEN REWRITE_TAC [DOW_PERIOD]), hyp;
  (doomsday y + d + 35 - doomsday_date y m) MOD 7 =
  day_of_week y m (d + 35) [second]
  proof
    1 <= m /\ m <= 12 /\ doomsday_date y m <= d + 35 [first2]
    proof
      now [sufficient3]
        assume 1 <= m /\ m <= 12 /\ 1 <= d /\ d <= days_in_month y m [hyp2];
        thus 1 <= m /\ m <= 12 /\ doomsday_date y m <= d + 35 by (MP_TAC (SPECL [`y:num`; `m:num`] DOOMSDAY_DATE_BOUND) THEN ASM_ARITH_TAC), hyp2;
      end;
    qed by RULE_ASSUM_TAC (REWRITE_RULE [valid_date]), hyp, sufficient3;
    day_of_week y m (d + 35) =
    (doomsday y + (d + 35) - doomsday_date y m) MOD 7
    ==> (doomsday y + d + 35 - doomsday_date y m) MOD 7 =
        day_of_week y m (d + 35) [second2]
    proof
      now [sufficient8]
        assume 1 <= m /\ m <= 12 /\ 1 <= d /\ d <= days_in_month y m [hyp3];
        thus (1 <= m /\ m <= 12
         ==> 1 <= doomsday_date y m /\ doomsday_date y m <= 29)
        ==> doomsday y + d + 35 - doomsday_date y m =
            doomsday y + (d + 35) - doomsday_date y m by ASM_ARITH_TAC, hyp3;
      end;
      (1 <= m /\ m <= 12
       ==> 1 <= doomsday_date y m /\ doomsday_date y m <= 29)
      ==> doomsday y + d + 35 - doomsday_date y m =
          doomsday y + (d + 35) - doomsday_date y m [sufficient7] by RULE_ASSUM_TAC (REWRITE_RULE [valid_date]), hyp, sufficient8;
      doomsday y + d + 35 - doomsday_date y m =
      doomsday y + (d + 35) - doomsday_date y m [sufficient6] by MP_TAC (SPECL [`y:num`; `m:num`] DOOMSDAY_DATE_BOUND), hyp, sufficient7;
      (MOD) (doomsday y + d + 35 - doomsday_date y m) =
      (MOD) (doomsday y + (d + 35) - doomsday_date y m) [sufficient5] by AP_TERM_TAC, sufficient6;
      (doomsday y + d + 35 - doomsday_date y m) MOD 7 =
      (doomsday y + (d + 35) - doomsday_date y m) MOD 7 [sufficient4] by AP_THM_TAC, hyp, sufficient5;
    qed by DISCH_THEN SUBST1_TAC, hyp, sufficient4;
    (1 <= m /\ m <= 12 /\ doomsday_date y m <= d + 35
     ==> day_of_week y m (d + 35) =
         (doomsday y + (d + 35) - doomsday_date y m) MOD 7)
    ==> (doomsday y + d + 35 - doomsday_date y m) MOD 7 =
        day_of_week y m (d + 35) [sufficient2] by ANTS_TAC, hyp, first2, second2;
  qed by MP_TAC
    (SPECL [`y:num`; `m:num`; `d + 35`]
       DOW_FROM_DOOMSDAY), hyp, sufficient2;
  (doomsday y + d + 35 - doomsday_date y m) MOD 7 = day_of_week y m d [sufficient] by SUBGOAL_THEN `day_of_week y m d = day_of_week y m (d + 35)`
    SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [doomsday_algorithm], sufficient;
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
  ("@binding:Examples/doomsday.ml:662:4:DOOMSDAY_DAY_CORRECT:0", {miz|forall y m d.
    valid_date (y,m,d)
    ==> doomsday_day y m d = dayname (day_of_week y m d) by (REWRITE_TAC [doomsday_day] THEN MESON_TAC [DOOMSDAY_ALGORITHM_CORRECT]);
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
  ("@binding:Examples/doomsday.ml:687:4:DAY_1776_7_4:0", {miz|doomsday_day 1776 7 4 = Thursday by CONV_TAC DOOMSDAY_DAY_CONV;
|miz}));;

let DAY_1969_7_20 = Miz3_inline.prove
 (`doomsday_day 1969 7 20 = Sunday`,
  ("@binding:Examples/doomsday.ml:691:4:DAY_1969_7_20:0", {miz|doomsday_day 1969 7 20 = Sunday by CONV_TAC DOOMSDAY_DAY_CONV;
|miz}));;

let DAY_1989_11_9 = Miz3_inline.prove
 (`doomsday_day 1989 11 9 = Thursday`,
  ("@binding:Examples/doomsday.ml:695:4:DAY_1989_11_9:0", {miz|doomsday_day 1989 11 9 = Thursday by CONV_TAC DOOMSDAY_DAY_CONV;
|miz}));;

let DAY_2000_1_1 = Miz3_inline.prove
 (`doomsday_day 2000 1 1 = Saturday`,
  ("@binding:Examples/doomsday.ml:699:4:DAY_2000_1_1:0", {miz|doomsday_day 2000 1 1 = Saturday by CONV_TAC DOOMSDAY_DAY_CONV;
|miz}));;

let DAY_2026_3_26 = Miz3_inline.prove
 (`doomsday_day 2026 3 26 = Thursday`,
  ("@binding:Examples/doomsday.ml:703:4:DAY_2026_3_26:0", {miz|doomsday_day 2026 3 26 = Thursday by CONV_TAC DOOMSDAY_DAY_CONV;
|miz}));;

let DAY_1966_12_14 = Miz3_inline.prove
 (`doomsday_day 1966 12 14 = Wednesday`,
  ("@binding:Examples/doomsday.ml:707:4:DAY_1966_12_14:0", {miz|doomsday_day 1966 12 14 = Wednesday by CONV_TAC DOOMSDAY_DAY_CONV;
|miz}));;

let DAY_2005_03_25 = Miz3_inline.prove
 (`doomsday_day 2005 03 25 = Friday`,
  ("@binding:Examples/doomsday.ml:711:4:DAY_2005_03_25:0", {miz|doomsday_day 2005 3 25 = Friday by CONV_TAC DOOMSDAY_DAY_CONV;
|miz}));;

(* ========================================================================= *)
(* Calculation with rational-valued reals.                                   *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(* ========================================================================= *)

needs "real.ml";;

(* ------------------------------------------------------------------------- *)
(* Constant for decimal fractions written #xxx.yyy                           *)
(* ------------------------------------------------------------------------- *)

let DECIMAL = new_definition
  `DECIMAL x y = &x / &y`;;

(* ------------------------------------------------------------------------- *)
(* Various handy lemmas.                                                     *)
(* ------------------------------------------------------------------------- *)

let RAT_LEMMA1 = Miz3_inline.prove
 (`~(y1 = &0) /\ ~(y2 = &0) ==>
      ((x1 / y1) + (x2 / y2) = (x1 * y2 + x2 * y1) * inv(y1) * inv(y2))`,
  ("@binding:calc_rat.ml:23:4:RAT_LEMMA1:0", {miz|parameter x1 x2 y1 y2 be real;
~((y1:real) = (real_of_num:num->real)0) /\
~((y2:real) = (real_of_num:num->real)0)
==> (real_add:real->real->real)
    ((real_div:real->real->real) (x1:real) (y1:real))
    ((real_div:real->real->real) (x2:real) (y2:real)) =
    (real_mul:real->real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (x1:real) (y2:real))
    ((real_mul:real->real->real) (x2:real) (y1:real)))
    ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
    ((real_inv:real->real) (y2:real))) [1]
proof
  ~((y2:real) = (real_of_num:num->real)0)
  ==> ~((y1:real) = (real_of_num:num->real)0)
  ==> (real_add:real->real->real)
      ((real_div:real->real->real) (x1:real) (y1:real))
      ((real_div:real->real->real) (x2:real) (y2:real)) =
      (real_mul:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) (x1:real) (y2:real))
      ((real_mul:real->real->real) (x2:real) (y1:real)))
      ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
      ((real_inv:real->real) (y2:real))) [2]
  proof
    assume ~((y2:real) = (real_of_num:num->real)0) [3];
    assume ~((y1:real) = (real_of_num:num->real)0) [4];
    (real_mul:real->real->real) (y2:real)
    ((real_inv:real->real) (y2:real)) =
    (real_of_num:num->real)1 [5]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_MUL_RINV),4,3,3;
    (real_of_num:num->real)1 =
    (real_mul:real->real->real) (y2:real)
    ((real_inv:real->real) (y2:real)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC SYM_CONV),4,3,5;
    (real_inv:real->real) (y1:real) = (real_of_num:num->real)0 \/
    (real_of_num:num->real)1 =
    (real_mul:real->real->real) (y2:real)
    ((real_inv:real->real) (y2:real)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ2_TAC),4,3,6;
    (real_mul:real->real->real) ((real_inv:real->real) (y1:real))
    ((real_of_num:num->real)1) =
    (real_mul:real->real->real) ((real_inv:real->real) (y1:real))
    ((real_mul:real->real->real) (y2:real)
    ((real_inv:real->real) (y2:real))) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_EQ_MUL_LCANCEL]),4,3,7;
    (real_mul:real->real->real) ((real_inv:real->real) (y1:real))
    ((real_of_num:num->real)1) =
    (real_mul:real->real->real)
    ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
    (y2:real))
    ((real_inv:real->real) (y2:real)) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC]),4,3,8;
    (real_inv:real->real) (y1:real) =
    (real_mul:real->real->real)
    ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
    (y2:real))
    ((real_inv:real->real) (y2:real)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID]),4,3,9;
    (real_inv:real->real) (y1:real) =
    (real_mul:real->real->real) (y2:real)
    ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
    ((real_inv:real->real) (y2:real))) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC
  [AC REAL_MUL_AC
     (parse_term
        "(real_mul:real->real->real) (a:real)\n((real_mul:real->real->real) (b:real) (c:real)) =\n(real_mul:real->real->real) ((real_mul:real->real->real) (b:real) (a:real))\n(c:real)")]),4,3,10;
    (real_mul:real->real->real) (x1:real)
    ((real_inv:real->real) (y1:real)) =
    (real_mul:real->real->real) (x1:real)
    ((real_mul:real->real->real) (y2:real)
    ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
    ((real_inv:real->real) (y2:real)))) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),4,3,11;
    (real_mul:real->real->real) (x1:real)
    ((real_inv:real->real) (y1:real)) =
    (real_mul:real->real->real)
    ((real_mul:real->real->real) (x1:real) (y2:real))
    ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
    ((real_inv:real->real) (y2:real))) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC]),4,3,12;
    (real_mul:real->real->real) (y1:real)
    ((real_inv:real->real) (y1:real)) =
    (real_of_num:num->real)1 [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_MUL_RINV),4,3,4;
    (real_of_num:num->real)1 =
    (real_mul:real->real->real) (y1:real)
    ((real_inv:real->real) (y1:real)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC SYM_CONV),4,3,14;
    (x2:real) = (real_of_num:num->real)0 \/
    (real_of_num:num->real)1 =
    (real_mul:real->real->real) (y1:real)
    ((real_inv:real->real) (y1:real)) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ2_TAC),4,3,15;
    (real_mul:real->real->real) (x2:real) ((real_of_num:num->real)1) =
    (real_mul:real->real->real) (x2:real)
    ((real_mul:real->real->real) (y1:real)
    ((real_inv:real->real) (y1:real))) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_EQ_MUL_LCANCEL]),4,3,16;
    (real_mul:real->real->real) (x2:real) ((real_of_num:num->real)1) =
    (real_mul:real->real->real)
    ((real_mul:real->real->real) (x2:real) (y1:real))
    ((real_inv:real->real) (y1:real)) [18]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC]),4,3,17;
    (x2:real) =
    (real_mul:real->real->real)
    ((real_mul:real->real->real) (x2:real) (y1:real))
    ((real_inv:real->real) (y1:real)) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID]),4,3,18;
    (real_mul:real->real->real) (x2:real) =
    (real_mul:real->real->real)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) (x2:real) (y1:real))
    ((real_inv:real->real) (y1:real))) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),4,3,19;
    (real_mul:real->real->real) (x2:real)
    ((real_inv:real->real) (y2:real)) =
    (real_mul:real->real->real)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) (x2:real) (y1:real))
    ((real_inv:real->real) (y1:real)))
    ((real_inv:real->real) (y2:real)) [21]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_THM_TAC),4,3,20;
    (real_mul:real->real->real) (x2:real)
    ((real_inv:real->real) (y2:real)) =
    (real_mul:real->real->real)
    ((real_mul:real->real->real) (x2:real) (y1:real))
    ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
    ((real_inv:real->real) (y2:real))) [22]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_MUL_ASSOC]),4,3,21;
    (real_add:real->real->real)
    ((real_mul:real->real->real) (x1:real)
    ((real_inv:real->real) (y1:real)))
    ((real_mul:real->real->real) (x2:real)
    ((real_inv:real->real) (y2:real))) =
    (real_add:real->real->real)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) (x1:real) (y2:real))
    ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
    ((real_inv:real->real) (y2:real))))
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) (x2:real) (y1:real))
    ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
    ((real_inv:real->real) (y2:real)))) [23]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (BINOP_TAC),4,3,13,22;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_div; REAL_ADD_RDISTRIB]),4,3,23;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let RAT_LEMMA2 = Miz3_inline.prove
 (`&0 < y1 /\ &0 < y2 ==>
      ((x1 / y1) + (x2 / y2) = (x1 * y2 + x2 * y1) * inv(y1) * inv(y2))`,
  ("@binding:calc_rat.ml:35:4:RAT_LEMMA2:0", {miz|parameter x1 x2 y1 y2 be real;
(real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real) /\
(real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real)
==> (real_add:real->real->real)
    ((real_div:real->real->real) (x1:real) (y1:real))
    ((real_div:real->real->real) (x2:real) (y2:real)) =
    (real_mul:real->real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (x1:real) (y2:real))
    ((real_mul:real->real->real) (x2:real) (y1:real)))
    ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
    ((real_inv:real->real) (y2:real))) [1]
proof
  assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
         (y1:real) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0)
         (y2:real) [2];
  (y1:real) = (real_of_num:num->real)0
  ==> ~(real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real) \/
      ~(real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real) [3]
  proof
    assume (y1:real) = (real_of_num:num->real)0 [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_LT_REFL]),4;
  (y2:real) = (real_of_num:num->real)0
  ==> ~(real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real) \/
      ~(real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real) [5]
  proof
    assume (y2:real) = (real_of_num:num->real)0 [6];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_LT_REFL]),6;
  (y1:real) = (real_of_num:num->real)0 \/
  (y2:real) = (real_of_num:num->real)0
  ==> ~(real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real) \/
      ~(real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real) [7]
    by MIZ3_HOL_BRANCHES [] 2 (STRIP_TAC),3,5;
  ~(~((y1:real) = (real_of_num:num->real)0) /\
    ~((y2:real) = (real_of_num:num->real)0))
  ==> ~((real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real)) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DE_MORGAN_THM]),7;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real)
  ==> ~((y1:real) = (real_of_num:num->real)0) /\
      ~((y2:real) = (real_of_num:num->real)0) [9]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),8;
  ~((y1:real) = (real_of_num:num->real)0) /\
  ~((y2:real) = (real_of_num:num->real)0) [10]
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),2,9;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC RAT_LEMMA1),2,10;
|miz}));;

let RAT_LEMMA3 = Miz3_inline.prove
 (`&0 < y1 /\ &0 < y2 ==>
      ((x1 / y1) - (x2 / y2) = (x1 * y2 - x2 * y1) * inv(y1) * inv(y2))`,
  ("@binding:calc_rat.ml:43:4:RAT_LEMMA3:0", {miz|parameter x1 x2 y1 y2 be real;
(real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real) /\
(real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real)
==> (real_sub:real->real->real)
    ((real_div:real->real->real) (x1:real) (y1:real))
    ((real_div:real->real->real) (x2:real) (y2:real)) =
    (real_mul:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) (x1:real) (y2:real))
    ((real_mul:real->real->real) (x2:real) (y1:real)))
    ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
    ((real_inv:real->real) (y2:real))) [1]
proof
  (!(x1':real) (x2':real).
       (real_add:real->real->real)
       ((real_mul:real->real->real) (x1':real)
       ((real_inv:real->real) (y1:real)))
       ((real_mul:real->real->real) (x2':real)
       ((real_inv:real->real) (y2:real))) =
       (real_mul:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) (x1':real) (y2:real))
       ((real_mul:real->real->real) (x2':real) (y1:real)))
       ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
       ((real_inv:real->real) (y2:real))))
  ==> (real_sub:real->real->real)
      ((real_mul:real->real->real) (x1:real)
      ((real_inv:real->real) (y1:real)))
      ((real_mul:real->real->real) (x2:real)
      ((real_inv:real->real) (y2:real))) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) (x1:real) (y2:real))
      ((real_mul:real->real->real) (x2:real) (y1:real)))
      ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
      ((real_inv:real->real) (y2:real))) [2]
  proof
    assume !(x1:real) (x2:real).
               (real_add:real->real->real)
               ((real_mul:real->real->real) (x1:real)
               ((real_inv:real->real) (y1:real)))
               ((real_mul:real->real->real) (x2:real)
               ((real_inv:real->real) (y2:real))) =
               (real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (x1:real) (y2:real))
               ((real_mul:real->real->real) (x2:real) (y1:real)))
               ((real_mul:real->real->real)
                ((real_inv:real->real) (y1:real))
               ((real_inv:real->real) (y2:real))) [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [real_sub; GSYM REAL_MUL_LNEG]),3;
  (!(x1':real) (x2':real).
       (real_add:real->real->real)
       ((real_div:real->real->real) (x1':real) (y1:real))
       ((real_div:real->real->real) (x2':real) (y2:real)) =
       (real_mul:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) (x1':real) (y2:real))
       ((real_mul:real->real->real) (x2':real) (y1:real)))
       ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
       ((real_inv:real->real) (y2:real))))
  ==> (real_sub:real->real->real)
      ((real_div:real->real->real) (x1:real) (y1:real))
      ((real_div:real->real->real) (x2:real) (y2:real)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) (x1:real) (y2:real))
      ((real_mul:real->real->real) (x2:real) (y1:real)))
      ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
      ((real_inv:real->real) (y2:real))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_div]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) ((o) MP_TAC GEN_ALL) (MATCH_MP RAT_LEMMA2))),4;
|miz}));;

let RAT_LEMMA4 = Miz3_inline.prove
 (`&0 < y1 /\ &0 < y2 ==> (x1 / y1 <= x2 / y2 <=> x1 * y2 <= x2 * y1)`,
  ("@binding:calc_rat.ml:50:4:RAT_LEMMA4:0", {miz|parameter x1 y2 x2 y1 be real;
(real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real) /\
(real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real)
==> (real_le:real->real->bool)
    ((real_div:real->real->real) (x1:real) (y1:real))
    ((real_div:real->real->real) (x2:real) (y2:real)) =
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (x1:real) (y2:real))
    ((real_mul:real->real->real) (x2:real) (y1:real)) [1]
proof
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real)
  ==> (real_le:real->real->bool)
      ((real_div:real->real->real) (x1:real) (y1:real))
      ((real_div:real->real->real) (x2:real) (y2:real)) =
      (real_le:real->real->bool)
      ((real_mul:real->real->real) (x1:real) (y2:real))
      ((real_mul:real->real->real) (x2:real) (y1:real)) [2]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y2:real) /\
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y1:real) [3];
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_inv:real->real) (y1:real)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LT_INV),3,4;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) (x2:real) (y1:real))
      ((real_mul:real->real->real) (x1:real) (y2:real)))
     ((real_inv:real->real) (y2:real)))
    ((real_inv:real->real) (y1:real))) =
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) (x2:real) (y1:real))
     ((real_mul:real->real->real) (x1:real) (y2:real)))
    ((real_inv:real->real) (y2:real))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"&0 < y ==> (&0 <= x * y <=> &0 <= x)\"),\n      (thenl_ (then_ (then_ DISCH_TAC EQ_TAC) DISCH_TAC)\n         [thenl_ (SUBGOAL_THEN (parse_term \"&0 <= x * (y * inv y)\") MP_TAC)\n            [then_\n               (then_\n                  (then_\n                     (then_\n                        (then_ (REWRITE_TAC [REAL_MUL_ASSOC])\n                           (MATCH_MP_TAC REAL_LE_MUL)) (ASM_REWRITE_TAC []))\n                     (MATCH_MP_TAC REAL_LE_INV))\n                  (MATCH_MP_TAC REAL_LT_IMP_LE)) (ASM_REWRITE_TAC []);\n            then_\n              (then_\n                 (then_\n                    (SUBGOAL_THEN (parse_term \"y * inv y = &1\")\n                       (fun th -> REWRITE_TAC [th; REAL_MUL_RID]))\n                    (MATCH_MP_TAC REAL_MUL_RINV))\n                 (UNDISCH_TAC (parse_term \"&0 < y\"))) REAL_ARITH_TAC];\n         then_\n           (then_ (then_ (MATCH_MP_TAC REAL_LE_MUL) (ASM_REWRITE_TAC []))\n              (MATCH_MP_TAC REAL_LT_IMP_LE)) (ASM_REWRITE_TAC [])])) in\nMATCH_MP_TAC lemma"),3,5;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real) [7]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_inv:real->real) (y2:real)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LT_INV),3,7;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) (x2:real) (y1:real))
     ((real_mul:real->real->real) (x1:real) (y2:real)))
    ((real_inv:real->real) (y2:real))) =
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) (x2:real) (y1:real))
    ((real_mul:real->real->real) (x1:real) (y2:real))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"&0 < y ==> (&0 <= x * y <=> &0 <= x)\"),\n      (thenl_ (then_ (then_ DISCH_TAC EQ_TAC) DISCH_TAC)\n         [thenl_ (SUBGOAL_THEN (parse_term \"&0 <= x * (y * inv y)\") MP_TAC)\n            [then_\n               (then_\n                  (then_\n                     (then_\n                        (then_ (REWRITE_TAC [REAL_MUL_ASSOC])\n                           (MATCH_MP_TAC REAL_LE_MUL)) (ASM_REWRITE_TAC []))\n                     (MATCH_MP_TAC REAL_LE_INV))\n                  (MATCH_MP_TAC REAL_LT_IMP_LE)) (ASM_REWRITE_TAC []);\n            then_\n              (then_\n                 (then_\n                    (SUBGOAL_THEN (parse_term \"y * inv y = &1\")\n                       (fun th -> REWRITE_TAC [th; REAL_MUL_RID]))\n                    (MATCH_MP_TAC REAL_MUL_RINV))\n                 (UNDISCH_TAC (parse_term \"&0 < y\"))) REAL_ARITH_TAC];\n         then_\n           (then_ (then_ (MATCH_MP_TAC REAL_LE_MUL) (ASM_REWRITE_TAC []))\n              (MATCH_MP_TAC REAL_LT_IMP_LE)) (ASM_REWRITE_TAC [])])) in\nMATCH_MP_TAC lemma"),3,8;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) (x2:real) (y1:real))
      ((real_mul:real->real->real) (x1:real) (y2:real)))
     ((real_inv:real->real) (y2:real)))
    ((real_inv:real->real) (y1:real))) =
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) (x2:real) (y1:real))
     ((real_mul:real->real->real) (x1:real) (y2:real)))
    ((real_inv:real->real) (y2:real))) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) (x2:real) (y1:real))
     ((real_mul:real->real->real) (x1:real) (y2:real)))
    ((real_inv:real->real) (y2:real))) =
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) (x2:real) (y1:real))
    ((real_mul:real->real->real) (x1:real) (y2:real))) [10]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,6,9;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) (x2:real) (y1:real))
     ((real_mul:real->real->real) (x1:real) (y2:real)))
    ((real_mul:real->real->real) ((real_inv:real->real) (y2:real))
    ((real_inv:real->real) (y1:real)))) =
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) (x2:real) (y1:real))
     ((real_mul:real->real->real) (x1:real) (y2:real)))
    ((real_inv:real->real) (y2:real))) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) (x2:real) (y1:real))
     ((real_mul:real->real->real) (x1:real) (y2:real)))
    ((real_inv:real->real) (y2:real))) =
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) (x2:real) (y1:real))
    ((real_mul:real->real->real) (x1:real) (y2:real))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_MUL_ASSOC]),3,10;
    ?(y:bool).
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real) (x2:real) (y1:real))
         ((real_mul:real->real->real) (x1:real) (y2:real)))
        ((real_mul:real->real->real) ((real_inv:real->real) (y2:real))
        ((real_inv:real->real) (y1:real)))) =
        (y:bool) /\
        (y:bool) =
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) (x2:real) (y1:real))
        ((real_mul:real->real->real) (x1:real) (y2:real))) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "&0 <= (x2 * y1 - x1 * y2) * inv y2")),3,11;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) (x2:real) (y1:real))
     ((real_mul:real->real->real) (x1:real) (y2:real)))
    ((real_mul:real->real->real) ((real_inv:real->real) (y2:real))
    ((real_inv:real->real) (y1:real)))) =
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) (x2:real) (y1:real))
    ((real_mul:real->real->real) (x1:real) (y2:real))) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_TRANS),3,12;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_sub:real->real->real)
     ((real_div:real->real->real) (x2:real) (y2:real))
    ((real_div:real->real->real) (x1:real) (y1:real))) =
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) (x2:real) (y1:real))
    ((real_mul:real->real->real) (x1:real) (y2:real))) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP RAT_LEMMA3 th])),3,13;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "a <= b <=> &0 <= b - a")]),3,14;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [CONJ_SYM]),2;
|miz}));;

let RAT_LEMMA5 = Miz3_inline.prove
 (`&0 < y1 /\ &0 < y2 ==> ((x1 / y1 = x2 / y2) <=> (x1 * y2 = x2 * y1))`,
  ("@binding:calc_rat.ml:74:4:RAT_LEMMA5:0", {miz|parameter x1 y2 x2 y1 be real;
(real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real) /\
(real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real)
==> ((real_div:real->real->real) (x1:real) (y1:real) =
     (real_div:real->real->real) (x2:real) (y2:real)) =
    (real_mul:real->real->real) (x1:real) (y2:real) =
    (real_mul:real->real->real) (x2:real) (y1:real) [1]
proof
  assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
         (y1:real) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0)
         (y2:real) [2];
  (real_le:real->real->bool)
  ((real_div:real->real->real) (x1:real) (y1:real))
  ((real_div:real->real->real) (x2:real) (y2:real)) =
  (real_le:real->real->bool)
  ((real_mul:real->real->real) (x1:real) (y2:real))
  ((real_mul:real->real->real) (x2:real) (y1:real)) [3]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC RAT_LEMMA4),2,2;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real) [4]
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),2;
  (real_le:real->real->bool)
  ((real_div:real->real->real) (x2:real) (y2:real))
  ((real_div:real->real->real) (x1:real) (y1:real)) =
  (real_le:real->real->bool)
  ((real_mul:real->real->real) (x2:real) (y1:real))
  ((real_mul:real->real->real) (x1:real) (y2:real)) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC RAT_LEMMA4),2,4;
  (real_le:real->real->bool)
  ((real_div:real->real->real) (x1:real) (y1:real))
  ((real_div:real->real->real) (x2:real) (y2:real)) =
  (real_le:real->real->bool)
  ((real_mul:real->real->real) (x1:real) (y2:real))
  ((real_mul:real->real->real) (x2:real) (y1:real)) /\
  (real_le:real->real->bool)
  ((real_div:real->real->real) (x2:real) (y2:real))
  ((real_div:real->real->real) (x1:real) (y1:real)) =
  (real_le:real->real->bool)
  ((real_mul:real->real->real) (x2:real) (y1:real))
  ((real_mul:real->real->real) (x1:real) (y2:real)) [6]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,3,5;
  ((real_le:real->real->bool)
   ((real_div:real->real->real) (x1:real) (y1:real))
   ((real_div:real->real->real) (x2:real) (y2:real)) /\
   (real_le:real->real->bool)
   ((real_div:real->real->real) (x2:real) (y2:real))
   ((real_div:real->real->real) (x1:real) (y1:real))) =
  ((real_le:real->real->bool)
   ((real_mul:real->real->real) (x1:real) (y2:real))
   ((real_mul:real->real->real) (x2:real) (y1:real)) /\
   (real_le:real->real->bool)
   ((real_mul:real->real->real) (x2:real) (y1:real))
   ((real_mul:real->real->real) (x1:real) (y2:real))) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a <=> a') /\\ (b <=> b') ==> (a /\\ b <=> a' /\\ b')"))),2,6;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_LE_ANTISYM]),2,7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Create trivial rational from integer or decimal, and postconvert back.    *)
(* ------------------------------------------------------------------------- *)

let REAL_INT_RAT_CONV =
  let pth = Miz3_inline.prove
   (`(&x = &x / &1) /\
     (--(&x) = --(&x) / &1) /\
     (DECIMAL x y = &x / &y) /\
     (--(DECIMAL x y) = --(&x) / &y)`,
    ("@binding:calc_rat.ml:85:12:__miz3_local_4161:0", {miz|parameter x y be num;
(real_of_num:num->real)(x:num) =
(real_div:real->real->real) ((real_of_num:num->real)(x:num))
((real_of_num:num->real)1) /\
(real_neg:real->real) ((real_of_num:num->real)(x:num)) =
(real_div:real->real->real)
((real_neg:real->real) ((real_of_num:num->real)(x:num)))
((real_of_num:num->real)1) /\
(DECIMAL:num->num->real) (x:num) (y:num) =
(real_div:real->real->real) ((real_of_num:num->real)(x:num))
((real_of_num:num->real)(y:num)) /\
(real_neg:real->real) ((DECIMAL:num->num->real) (x:num) (y:num)) =
(real_div:real->real->real)
((real_neg:real->real) ((real_of_num:num->real)(x:num)))
((real_of_num:num->real)(y:num)) [1]
proof
  (real_neg:real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)(x:num))
  ((real_of_num:num->real)(y:num))) =
  (real_div:real->real->real)
  ((real_neg:real->real) ((real_of_num:num->real)(x:num)))
  ((real_of_num:num->real)(y:num)) [2]
    by REWRITE_TAC [real_div; REAL_MUL_LNEG];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_DIV_1; DECIMAL]),2;
|miz})) in
  TRY_CONV(GEN_REWRITE_CONV I [pth]);;

(* ------------------------------------------------------------------------- *)
(* Relational operations.                                                    *)
(* ------------------------------------------------------------------------- *)

let REAL_RAT_LE_CONV =
  let pth = Miz3_inline.prove
   (`&0 < y1 ==> &0 < y2 ==> (x1 / y1 <= x2 / y2 <=> x1 * y2 <= x2 * y1)`,
    ("@binding:calc_rat.ml:99:12:__miz3_local_4695:0", {miz|parameter x1 y2 x2 y1 be real;
(real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real)
==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real)
==> (real_le:real->real->bool)
    ((real_div:real->real->real) (x1:real) (y1:real))
    ((real_div:real->real->real) (x2:real) (y2:real)) =
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (x1:real) (y2:real))
    ((real_mul:real->real->real) (x2:real) (y1:real)) [1] by REWRITE_TAC [IMP_IMP; RAT_LEMMA4];
|miz}))
  and x1 = `x1:real` and x2 = `x2:real`
  and y1 = `y1:real` and y2 = `y2:real`
  and dest_le = dest_binop `(<=)`
  and dest_div = dest_binop `(/)` in
  let RAW_REAL_RAT_LE_CONV tm =
    let l,r = dest_le tm in
    let lx,ly = dest_div l
    and rx,ry = dest_div r in
    let th0 = INST [lx,x1; ly,y1; rx,x2; ry,y2] pth in
    let th1 = funpow 2 (MP_CONV REAL_INT_LT_CONV) th0 in
    let th2 = (BINOP_CONV REAL_INT_MUL_CONV THENC REAL_INT_LE_CONV)
              (rand(concl th1)) in
    TRANS th1 th2 in
   BINOP_CONV REAL_INT_RAT_CONV THENC RAW_REAL_RAT_LE_CONV;;

let REAL_RAT_LT_CONV =
  let pth = Miz3_inline.prove
   (`&0 < y1 ==> &0 < y2 ==> (x1 / y1 < x2 / y2 <=> x1 * y2 < x2 * y1)`,
    ("@binding:calc_rat.ml:118:12:__miz3_local_5415:0", {miz|parameter x1 y2 x2 y1 be real;
(real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real)
==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real)
==> (real_lt:real->real->bool)
    ((real_div:real->real->real) (x1:real) (y1:real))
    ((real_div:real->real->real) (x2:real) (y2:real)) =
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) (x1:real) (y2:real))
    ((real_mul:real->real->real) (x2:real) (y1:real)) [1]
proof
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real)
  ==> ~(real_le:real->real->bool)
       ((real_div:real->real->real) (x2:real) (y2:real))
       ((real_div:real->real->real) (x1:real) (y1:real)) =
      ~(real_le:real->real->bool)
       ((real_mul:real->real->real) (x2:real) (y1:real))
       ((real_mul:real->real->real) (x1:real) (y2:real)) [2]
    by SIMP_TAC [TAUT (parse_term "(~a <=> ~b) <=> (a <=> b)"); RAT_LEMMA4];
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real)
  ==> (real_lt:real->real->bool)
      ((real_div:real->real->real) (x1:real) (y1:real))
      ((real_div:real->real->real) (x2:real) (y2:real)) =
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) (x1:real) (y2:real))
      ((real_mul:real->real->real) (x2:real) (y1:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [GSYM REAL_NOT_LE]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_IMP]),3;
|miz}))
  and x1 = `x1:real` and x2 = `x2:real`
  and y1 = `y1:real` and y2 = `y2:real`
  and dest_lt = dest_binop `(<)`
  and dest_div = dest_binop `(/)` in
  let RAW_REAL_RAT_LT_CONV tm =
    let l,r = dest_lt tm in
    let lx,ly = dest_div l
    and rx,ry = dest_div r in
    let th0 = INST [lx,x1; ly,y1; rx,x2; ry,y2] pth in
    let th1 = funpow 2 (MP_CONV REAL_INT_LT_CONV) th0 in
    let th2 = (BINOP_CONV REAL_INT_MUL_CONV THENC REAL_INT_LT_CONV)
              (rand(concl th1)) in
    TRANS th1 th2 in
   BINOP_CONV REAL_INT_RAT_CONV THENC RAW_REAL_RAT_LT_CONV;;

let REAL_RAT_GE_CONV =
  GEN_REWRITE_CONV I [real_ge] THENC REAL_RAT_LE_CONV;;

let REAL_RAT_GT_CONV =
  GEN_REWRITE_CONV I [real_gt] THENC REAL_RAT_LT_CONV;;

let REAL_RAT_EQ_CONV =
  let pth = Miz3_inline.prove
   (`&0 < y1 ==> &0 < y2 ==> ((x1 / y1 = x2 / y2) <=> (x1 * y2 = x2 * y1))`,
    ("@binding:calc_rat.ml:145:12:__miz3_local_6418:0", {miz|parameter x1 y2 x2 y1 be real;
(real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real)
==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real)
==> ((real_div:real->real->real) (x1:real) (y1:real) =
     (real_div:real->real->real) (x2:real) (y2:real)) =
    (real_mul:real->real->real) (x1:real) (y2:real) =
    (real_mul:real->real->real) (x2:real) (y1:real) [1] by REWRITE_TAC [IMP_IMP; RAT_LEMMA5];
|miz}))
  and x1 = `x1:real` and x2 = `x2:real`
  and y1 = `y1:real` and y2 = `y2:real`
  and dest_eq = dest_binop `(=) :real->real->bool`
  and dest_div = dest_binop `(/)` in
  let RAW_REAL_RAT_EQ_CONV tm =
    let l,r = dest_eq tm in
    let lx,ly = dest_div l
    and rx,ry = dest_div r in
    let th0 = INST [lx,x1; ly,y1; rx,x2; ry,y2] pth in
    let th1 = funpow 2 (MP_CONV REAL_INT_LT_CONV) th0 in
    let th2 = (BINOP_CONV REAL_INT_MUL_CONV THENC REAL_INT_EQ_CONV)
              (rand(concl th1)) in
    TRANS th1 th2 in
   BINOP_CONV REAL_INT_RAT_CONV THENC RAW_REAL_RAT_EQ_CONV;;

let REAL_RAT_SGN_CONV =
  GEN_REWRITE_CONV I [real_sgn] THENC
  RATOR_CONV(LAND_CONV REAL_RAT_LT_CONV) THENC
  (GEN_REWRITE_CONV I [CONJUNCT1(SPEC_ALL COND_CLAUSES)] ORELSEC
   (GEN_REWRITE_CONV I [CONJUNCT2(SPEC_ALL COND_CLAUSES)] THENC
    RATOR_CONV(LAND_CONV REAL_RAT_LT_CONV) THENC
    GEN_REWRITE_CONV I [COND_CLAUSES]));;

(* ------------------------------------------------------------------------- *)
(* The unary operations; all easy.                                           *)
(* ------------------------------------------------------------------------- *)

let REAL_RAT_NEG_CONV =
  let pth = Miz3_inline.prove
   (`(--(&0) = &0) /\
     (--(--(&n)) = &n) /\
     (--(&m / &n) = --(&m) / &n) /\
     (--(--(&m) / &n) = &m / &n) /\
     (--(DECIMAL m n) = --(&m) / &n)`,
    ("@binding:calc_rat.ml:176:12:__miz3_local_7729:0", {miz|parameter m n be num;
(real_neg:real->real) ((real_of_num:num->real)0) =
(real_of_num:num->real)0 /\
(real_neg:real->real)
((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
(real_of_num:num->real)(n:num) /\
(real_neg:real->real)
((real_div:real->real->real) ((real_of_num:num->real)(m:num))
((real_of_num:num->real)(n:num))) =
(real_div:real->real->real)
((real_neg:real->real) ((real_of_num:num->real)(m:num)))
((real_of_num:num->real)(n:num)) /\
(real_neg:real->real)
((real_div:real->real->real)
 ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
((real_of_num:num->real)(n:num))) =
(real_div:real->real->real) ((real_of_num:num->real)(m:num))
((real_of_num:num->real)(n:num)) /\
(real_neg:real->real) ((DECIMAL:num->num->real) (m:num) (n:num)) =
(real_div:real->real->real)
((real_neg:real->real) ((real_of_num:num->real)(m:num)))
((real_of_num:num->real)(n:num)) [1] by REWRITE_TAC
  [real_div; REAL_INV_NEG; REAL_MUL_LNEG; REAL_NEG_NEG; REAL_NEG_0; DECIMAL];
|miz}))
  and ptm = `(--)` in
  let conv1 = GEN_REWRITE_CONV I [pth] in
  fun tm -> try conv1 tm
            with Failure _ -> try
                let l,r = dest_comb tm in
                if l = ptm && is_realintconst r && dest_realintconst r >/ num_0
                then REFL tm
                else fail()
            with Failure _ -> failwith "REAL_RAT_NEG_CONV";;

let REAL_RAT_ABS_CONV =
  let pth = Miz3_inline.prove
   (`(abs(&n) = &n) /\
     (abs(--(&n)) = &n) /\
     (abs(&m / &n) = &m / &n) /\
     (abs(--(&m) / &n) = &m / &n) /\
     (abs(DECIMAL m n) = &m / &n) /\
     (abs(--(DECIMAL m n)) = &m / &n)`,
    ("@binding:calc_rat.ml:195:12:__miz3_local_8390:0", {miz|parameter m n be num;
(real_abs:real->real) ((real_of_num:num->real)(n:num)) =
(real_of_num:num->real)(n:num) /\
(real_abs:real->real)
((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
(real_of_num:num->real)(n:num) /\
(real_abs:real->real)
((real_div:real->real->real) ((real_of_num:num->real)(m:num))
((real_of_num:num->real)(n:num))) =
(real_div:real->real->real) ((real_of_num:num->real)(m:num))
((real_of_num:num->real)(n:num)) /\
(real_abs:real->real)
((real_div:real->real->real)
 ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
((real_of_num:num->real)(n:num))) =
(real_div:real->real->real) ((real_of_num:num->real)(m:num))
((real_of_num:num->real)(n:num)) /\
(real_abs:real->real) ((DECIMAL:num->num->real) (m:num) (n:num)) =
(real_div:real->real->real) ((real_of_num:num->real)(m:num))
((real_of_num:num->real)(n:num)) /\
(real_abs:real->real)
((real_neg:real->real) ((DECIMAL:num->num->real) (m:num) (n:num))) =
(real_div:real->real->real) ((real_of_num:num->real)(m:num))
((real_of_num:num->real)(n:num)) [1] by REWRITE_TAC [DECIMAL; REAL_ABS_DIV; REAL_ABS_NEG; REAL_ABS_NUM];
|miz})) in
  GEN_REWRITE_CONV I [pth];;

let REAL_RAT_INV_CONV =
  let pth1 = Miz3_inline.prove
   (`(inv(&0) = &0) /\
     (inv(&1) = &1) /\
     (inv(-- &1) = --(&1)) /\
     (inv(&1 / &n) = &n) /\
     (inv(-- &1 / &n) = -- &n)`,
    ("@binding:calc_rat.ml:206:13:__miz3_local_8731:0", {miz|parameter n be num;
(real_inv:real->real) ((real_of_num:num->real)0) =
(real_of_num:num->real)0 /\
(real_inv:real->real) ((real_of_num:num->real)1) =
(real_of_num:num->real)1 /\
(real_inv:real->real)
((real_neg:real->real) ((real_of_num:num->real)1)) =
(real_neg:real->real) ((real_of_num:num->real)1) /\
(real_inv:real->real)
((real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)(n:num))) =
(real_of_num:num->real)(n:num) /\
(real_inv:real->real)
((real_div:real->real->real)
 ((real_neg:real->real) ((real_of_num:num->real)1))
((real_of_num:num->real)(n:num))) =
(real_neg:real->real) ((real_of_num:num->real)(n:num)) [1]
proof
  (real_div:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_neg:real->real) ((real_of_num:num->real)1)) =
  (real_neg:real->real) ((real_of_num:num->real)(n:num)) [2]
    by REWRITE_TAC [real_div; REAL_INV_NEG; REAL_MUL_RNEG; REAL_INV_1; REAL_MUL_RID];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_INV_0; REAL_INV_1; REAL_INV_NEG; REAL_INV_DIV; REAL_DIV_1]),2;
|miz}))
  and pth2 = Miz3_inline.prove
   (`(inv(&n) = &1 / &n) /\
     (inv(--(&n)) = --(&1) / &n) /\
     (inv(&m / &n) = &n / &m) /\
     (inv(--(&m) / &n) = --(&n) / &m) /\
     (inv(DECIMAL m n) = &n / &m) /\
     (inv(--(DECIMAL m n)) = --(&n) / &m)`,
    ("@binding:calc_rat.ml:216:13:__miz3_local_9086:0", {miz|parameter n m be num;
(real_inv:real->real) ((real_of_num:num->real)(n:num)) =
(real_div:real->real->real) ((real_of_num:num->real)1)
((real_of_num:num->real)(n:num)) /\
(real_inv:real->real)
((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
(real_div:real->real->real)
((real_neg:real->real) ((real_of_num:num->real)1))
((real_of_num:num->real)(n:num)) /\
(real_inv:real->real)
((real_div:real->real->real) ((real_of_num:num->real)(m:num))
((real_of_num:num->real)(n:num))) =
(real_div:real->real->real) ((real_of_num:num->real)(n:num))
((real_of_num:num->real)(m:num)) /\
(real_inv:real->real)
((real_div:real->real->real)
 ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
((real_of_num:num->real)(n:num))) =
(real_div:real->real->real)
((real_neg:real->real) ((real_of_num:num->real)(n:num)))
((real_of_num:num->real)(m:num)) /\
(real_inv:real->real) ((DECIMAL:num->num->real) (m:num) (n:num)) =
(real_div:real->real->real) ((real_of_num:num->real)(n:num))
((real_of_num:num->real)(m:num)) /\
(real_inv:real->real)
((real_neg:real->real) ((DECIMAL:num->num->real) (m:num) (n:num))) =
(real_div:real->real->real)
((real_neg:real->real) ((real_of_num:num->real)(n:num)))
((real_of_num:num->real)(m:num)) [1]
proof
  (real_inv:real->real) ((real_of_num:num->real)(n:num)) =
  (real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)(n:num)) /\
  (real_inv:real->real)
  ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
  (real_div:real->real->real)
  ((real_neg:real->real) ((real_of_num:num->real)1))
  ((real_of_num:num->real)(n:num)) /\
  (real_div:real->real->real) ((real_of_num:num->real)(n:num))
  ((real_neg:real->real) ((real_of_num:num->real)(m:num))) =
  (real_div:real->real->real)
  ((real_neg:real->real) ((real_of_num:num->real)(n:num)))
  ((real_of_num:num->real)(m:num)) /\
  (real_inv:real->real)
  ((real_neg:real->real)
  ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
  ((real_of_num:num->real)(n:num)))) =
  (real_div:real->real->real)
  ((real_neg:real->real) ((real_of_num:num->real)(n:num)))
  ((real_of_num:num->real)(m:num)) [2] by REWRITE_TAC
  [REAL_INV_NEG;
  real_div;
  REAL_MUL_RNEG;
  REAL_MUL_AC;
  REAL_MUL_LID;
  REAL_MUL_LNEG;
  REAL_INV_MUL;
  REAL_INV_INV];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DECIMAL; REAL_INV_DIV]),2;
|miz})) in
  GEN_REWRITE_CONV I [pth1] ORELSEC
  GEN_REWRITE_CONV I [pth2];;

(* ------------------------------------------------------------------------- *)
(* Addition.                                                                 *)
(* ------------------------------------------------------------------------- *)

let REAL_RAT_ADD_CONV =
  let pth = Miz3_inline.prove
   (`&0 < y1 ==> &0 < y2 ==> &0 < y3 ==>
     ((x1 * y2 + x2 * y1) * y3 = x3 * y1 * y2)
     ==> (x1 / y1 + x2 / y2 = x3 / y3)`,
    ("@binding:calc_rat.ml:234:12:__miz3_local_9834:0", {miz|parameter x1 y1 x2 y2 x3 y3 be real;
(real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real)
==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real)
==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (y3:real)
==> (real_mul:real->real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (x1:real) (y2:real))
    ((real_mul:real->real->real) (x2:real) (y1:real)))
    (y3:real) =
    (real_mul:real->real->real) (x3:real)
    ((real_mul:real->real->real) (y1:real) (y2:real))
==> (real_add:real->real->real)
    ((real_div:real->real->real) (x1:real) (y1:real))
    ((real_div:real->real->real) (x2:real) (y2:real)) =
    (real_div:real->real->real) (x3:real) (y3:real) [1]
proof
  (real_mul:real->real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) (x1:real) (y2:real))
  ((real_mul:real->real->real) (x2:real) (y1:real)))
  (y3:real) =
  (real_mul:real->real->real) (x3:real)
  ((real_mul:real->real->real) (y1:real) (y2:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (y3:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real)
  ==> (real_add:real->real->real)
      ((real_div:real->real->real) (x1:real) (y1:real))
      ((real_div:real->real->real) (x2:real) (y2:real)) =
      (real_div:real->real->real) (x3:real) (y3:real) [2]
  proof
    assume (real_mul:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real) (x1:real) (y2:real))
           ((real_mul:real->real->real) (x2:real) (y1:real)))
           (y3:real) =
           (real_mul:real->real->real) (x3:real)
           ((real_mul:real->real->real) (y1:real) (y2:real)) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y3:real) [4];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y2:real) [5];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y1:real) [6];
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (y1:real) (y2:real)) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL),6,5,4,3,7;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (y1:real) (y2:real)) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y3:real) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (y1:real) (y2:real)) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y3:real)
    ==> (real_div:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (x1:real) (y2:real))
        ((real_mul:real->real->real) (x2:real) (y1:real)))
        ((real_mul:real->real->real) (y1:real) (y2:real)) =
        (real_div:real->real->real) (x3:real) (y3:real) [10]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (DISCH_THEN (fun th -> ASM_REWRITE_TAC [MATCH_MP RAT_LEMMA5 th])),6,5,4,3;
    (real_div:real->real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (x1:real) (y2:real))
    ((real_mul:real->real->real) (x2:real) (y1:real)))
    ((real_mul:real->real->real) (y1:real) (y2:real)) =
    (real_div:real->real->real) (x3:real) (y3:real) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < y1 * y2 /\\ &0 < y3") MP_TAC),6,5,4,3,9,10;
    (real_mul:real->real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (x1:real) (y2:real))
    ((real_mul:real->real->real) (x2:real) (y1:real)))
    ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
    ((real_inv:real->real) (y2:real))) =
    (real_div:real->real->real) (x3:real) (y3:real) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_INV_MUL; GSYM real_div]),6,5,4,3,11;
    (real_add:real->real->real)
    ((real_div:real->real->real) (x1:real) (y1:real))
    ((real_div:real->real->real) (x2:real) (y2:real)) =
    (real_mul:real->real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (x1:real) (y2:real))
    ((real_mul:real->real->real) (x2:real) (y1:real)))
    ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
    ((real_inv:real->real) (y2:real)))
    ==> (real_add:real->real->real)
        ((real_div:real->real->real) (x1:real) (y1:real))
        ((real_div:real->real->real) (x2:real) (y2:real)) =
        (real_div:real->real->real) (x3:real) (y3:real) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),6,5,4,3,12;
    ((real_lt:real->real->bool) ((real_of_num:num->real)0) (y1:real) /\
     (real_lt:real->real->bool) ((real_of_num:num->real)0) (y2:real)
     ==> (real_add:real->real->real)
         ((real_div:real->real->real) (x1:real) (y1:real))
         ((real_div:real->real->real) (x2:real) (y2:real)) =
         (real_mul:real->real->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) (x1:real) (y2:real))
         ((real_mul:real->real->real) (x2:real) (y1:real)))
         ((real_mul:real->real->real) ((real_inv:real->real) (y1:real))
         ((real_inv:real->real) (y2:real))))
    ==> (real_add:real->real->real)
        ((real_div:real->real->real) (x1:real) (y1:real))
        ((real_div:real->real->real) (x2:real) (y2:real)) =
        (real_div:real->real->real) (x3:real) (y3:real) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC RAT_LEMMA2),6,5,4,3,14;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT DISCH_TAC),2;
|miz}))
  and dest_divop = dest_binop `(/)`
  and dest_addop = dest_binop `(+)`
  and x1 = `x1:real` and x2 = `x2:real` and x3 = `x3:real`
  and y1 = `y1:real` and y2 = `y2:real` and y3 = `y3:real` in
  let RAW_REAL_RAT_ADD_CONV tm =
    let r1,r2 = dest_addop tm in
    let x1',y1' = dest_divop r1
    and x2',y2' = dest_divop r2 in
    let x1n = dest_realintconst x1' and y1n = dest_realintconst y1'
    and x2n = dest_realintconst x2' and y2n = dest_realintconst y2' in
    let x3n = x1n */ y2n +/ x2n */ y1n
    and y3n = y1n */ y2n in
    let d = gcd_num x3n y3n in
    let x3n' = quo_num x3n d and y3n' = quo_num y3n d in
    let x3n'',y3n'' = if y3n' >/ num 0 then x3n',y3n'
                      else minus_num x3n',minus_num y3n' in
    let x3' = mk_realintconst x3n'' and y3' = mk_realintconst y3n'' in
    let th0 = INST [x1',x1; y1',y1; x2',x2; y2',y2; x3',x3; y3',y3] pth in
    let th1 = funpow 3 (MP_CONV REAL_INT_LT_CONV) th0 in
    let tm2,tm3 = dest_eq(fst(dest_imp(concl th1))) in
    let th2 = (LAND_CONV (BINOP_CONV REAL_INT_MUL_CONV THENC
                          REAL_INT_ADD_CONV) THENC
               REAL_INT_MUL_CONV) tm2
    and th3 = (RAND_CONV REAL_INT_MUL_CONV THENC REAL_INT_MUL_CONV) tm3 in
    MP th1 (TRANS th2 (SYM th3)) in
   BINOP_CONV REAL_INT_RAT_CONV THENC
   RAW_REAL_RAT_ADD_CONV THENC TRY_CONV(GEN_REWRITE_CONV I [REAL_DIV_1]);;

(* ------------------------------------------------------------------------- *)
(* Subtraction.                                                              *)
(* ------------------------------------------------------------------------- *)

let REAL_RAT_SUB_CONV =
  let pth = Miz3_inline.prove
   (`x - y = x + --y`,
    ("@binding:calc_rat.ml:280:12:__miz3_local_11989:0", {miz|parameter x y be real;
(real_sub:real->real->real) (x:real) (y:real) =
(real_add:real->real->real) (x:real) ((real_neg:real->real) (y:real)) [1] by REWRITE_TAC [real_sub];
|miz})) in
  GEN_REWRITE_CONV I [pth] THENC
  RAND_CONV REAL_RAT_NEG_CONV THENC REAL_RAT_ADD_CONV;;

(* ------------------------------------------------------------------------- *)
(* Multiplication.                                                           *)
(* ------------------------------------------------------------------------- *)

let REAL_RAT_MUL_CONV =
  let pth_nocancel = Miz3_inline.prove
   (`(x1 / y1) * (x2 / y2) = (x1 * x2) / (y1 * y2)`,
    ("@binding:calc_rat.ml:291:21:__miz3_local_12424:0", {miz|parameter x1 x2 y1 y2 be real;
(real_mul:real->real->real)
((real_div:real->real->real) (x1:real) (y1:real))
((real_div:real->real->real) (x2:real) (y2:real)) =
(real_div:real->real->real)
((real_mul:real->real->real) (x1:real) (x2:real))
((real_mul:real->real->real) (y1:real) (y2:real)) [1] by REWRITE_TAC [real_div; REAL_INV_MUL; REAL_MUL_AC];
|miz}))
  and pth_cancel = Miz3_inline.prove
   (`~(d1 = &0) /\ ~(d2 = &0) /\
     (d1 * u1 = x1) /\ (d2 * u2 = x2) /\
     (d2 * v1 = y1) /\ (d1 * v2 = y2)
     ==> ((x1 / y1) * (x2 / y2) = (u1 * u2) / (v1 * v2))`,
    ("@binding:calc_rat.ml:294:19:__miz3_local_12556:0", {miz|parameter d2 d1 x1 y1 x2 y2 u1 u2 v1 v2 be real;
~((d1:real) = (real_of_num:num->real)0) /\
~((d2:real) = (real_of_num:num->real)0) /\
(real_mul:real->real->real) (d1:real) (u1:real) = (x1:real) /\
(real_mul:real->real->real) (d2:real) (u2:real) = (x2:real) /\
(real_mul:real->real->real) (d2:real) (v1:real) = (y1:real) /\
(real_mul:real->real->real) (d1:real) (v2:real) = (y2:real)
==> (real_mul:real->real->real)
    ((real_div:real->real->real) (x1:real) (y1:real))
    ((real_div:real->real->real) (x2:real) (y2:real)) =
    (real_div:real->real->real)
    ((real_mul:real->real->real) (u1:real) (u2:real))
    ((real_mul:real->real->real) (v1:real) (v2:real)) [1]
proof
  ~((d1:real) = (real_of_num:num->real)0)
  ==> ~((d2:real) = (real_of_num:num->real)0) /\
      (real_mul:real->real->real) (d1:real) (u1:real) = (x1:real) /\
      (real_mul:real->real->real) (d2:real) (u2:real) = (x2:real) /\
      (real_mul:real->real->real) (d2:real) (v1:real) = (y1:real) /\
      (real_mul:real->real->real) (d1:real) (v2:real) = (y2:real)
  ==> (real_mul:real->real->real)
      ((real_div:real->real->real) (x1:real) (y1:real))
      ((real_div:real->real->real) (x2:real) (y2:real)) =
      (real_div:real->real->real)
      ((real_mul:real->real->real) (u1:real) (u2:real))
      ((real_mul:real->real->real) (v1:real) (v2:real)) [2]
  proof
    assume ~((d1:real) = (real_of_num:num->real)0) [3];
    ~((d2:real) = (real_of_num:num->real)0)
    ==> (real_mul:real->real->real) (d1:real) (u1:real) = (x1:real) /\
        (real_mul:real->real->real) (d2:real) (u2:real) = (x2:real) /\
        (real_mul:real->real->real) (d2:real) (v1:real) = (y1:real) /\
        (real_mul:real->real->real) (d1:real) (v2:real) = (y2:real)
    ==> (real_mul:real->real->real)
        ((real_div:real->real->real) (x1:real) (y1:real))
        ((real_div:real->real->real) (x2:real) (y2:real)) =
        (real_div:real->real->real)
        ((real_mul:real->real->real) (u1:real) (u2:real))
        ((real_mul:real->real->real) (v1:real) (v2:real)) [4]
    proof
      assume ~((d2:real) = (real_of_num:num->real)0) [5];
      (real_mul:real->real->real)
      ((real_mul:real->real->real) (u1:real) (u2:real))
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_inv:real->real) (v1:real))
       ((real_inv:real->real) (v2:real)))
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_inv:real->real) (d2:real))
       (d2:real))
      ((real_mul:real->real->real) ((real_inv:real->real) (d1:real))
      (d1:real)))) =
      (real_mul:real->real->real)
      ((real_mul:real->real->real) (u1:real) (u2:real))
      ((real_mul:real->real->real) ((real_inv:real->real) (v1:real))
      ((real_inv:real->real) (v2:real))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [REAL_MUL_LINV; REAL_MUL_RID]),3,5;
      (real_mul:real->real->real)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) (d1:real) (u1:real))
      ((real_mul:real->real->real) ((real_inv:real->real) (d2:real))
      ((real_inv:real->real) (v1:real))))
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) (d2:real) (u2:real))
      ((real_mul:real->real->real) ((real_inv:real->real) (d1:real))
      ((real_inv:real->real) (v2:real)))) =
      (real_mul:real->real->real)
      ((real_mul:real->real->real) (u1:real) (u2:real))
      ((real_mul:real->real->real) ((real_inv:real->real) (v1:real))
      ((real_inv:real->real) (v2:real))) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC
  [AC REAL_MUL_AC
     (parse_term
        "(real_mul:real->real->real)\n((real_mul:real->real->real)\n ((real_mul:real->real->real) (d1:real) (u1:real))\n((real_mul:real->real->real) (id2:real) (iv1:real)))\n((real_mul:real->real->real)\n ((real_mul:real->real->real) (d2:real) (u2:real))\n((real_mul:real->real->real) (id1:real) (iv2:real))) =\n(real_mul:real->real->real) ((real_mul:real->real->real) (u1:real) (u2:real))\n((real_mul:real->real->real)\n ((real_mul:real->real->real) (iv1:real) (iv2:real))\n((real_mul:real->real->real)\n ((real_mul:real->real->real) (id2:real) (d2:real))\n((real_mul:real->real->real) (id1:real) (d1:real))))")]),3,5,6;
      (real_mul:real->real->real)
      ((real_div:real->real->real)
       ((real_mul:real->real->real) (d1:real) (u1:real))
      ((real_mul:real->real->real) (d2:real) (v1:real)))
      ((real_div:real->real->real)
       ((real_mul:real->real->real) (d2:real) (u2:real))
      ((real_mul:real->real->real) (d1:real) (v2:real))) =
      (real_div:real->real->real)
      ((real_mul:real->real->real) (u1:real) (u2:real))
      ((real_mul:real->real->real) (v1:real) (v2:real)) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [real_div; REAL_INV_MUL]),3,5,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ((o) SUBST1_TAC SYM))),3,5,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
|miz}))
  and dest_divop = dest_binop `(/)`
  and dest_mulop = dest_binop `(*)`
  and x1 = `x1:real` and x2 = `x2:real`
  and y1 = `y1:real` and y2 = `y2:real`
  and u1 = `u1:real` and u2 = `u2:real`
  and v1 = `v1:real` and v2 = `v2:real`
  and d1 = `d1:real` and d2 = `d2:real` in
  let RAW_REAL_RAT_MUL_CONV tm =
    let r1,r2 = dest_mulop tm in
    let x1',y1' = dest_divop r1
    and x2',y2' = dest_divop r2 in
    let x1n = dest_realintconst x1' and y1n = dest_realintconst y1'
    and x2n = dest_realintconst x2' and y2n = dest_realintconst y2' in
    let d1n = gcd_num x1n y2n
    and d2n = gcd_num x2n y1n in
    if d1n =/ num_1 && d2n =/ num_1 then
      let th0 = INST [x1',x1; y1',y1; x2',x2; y2',y2] pth_nocancel in
      let th1 = BINOP_CONV REAL_INT_MUL_CONV (rand(concl th0)) in
      TRANS th0 th1
    else
      let u1n = quo_num x1n d1n
      and u2n = quo_num x2n d2n
      and v1n = quo_num y1n d2n
      and v2n = quo_num y2n d1n in
      let u1' = mk_realintconst u1n
      and u2' = mk_realintconst u2n
      and v1' = mk_realintconst v1n
      and v2' = mk_realintconst v2n
      and d1' = mk_realintconst d1n
      and d2' = mk_realintconst d2n in
      let th0 = INST [x1',x1; y1',y1; x2',x2; y2',y2;
                      u1',u1; v1',v1; u2',u2; v2',v2; d1',d1; d2',d2]
                     pth_cancel in
      let th1 = EQT_ELIM(REAL_INT_REDUCE_CONV(lhand(concl th0))) in
      let th2 = MP th0 th1 in
      let th3 = BINOP_CONV REAL_INT_MUL_CONV (rand(concl th2)) in
      TRANS th2 th3 in
   BINOP_CONV REAL_INT_RAT_CONV THENC
   RAW_REAL_RAT_MUL_CONV THENC TRY_CONV(GEN_REWRITE_CONV I [REAL_DIV_1]);;

(* ------------------------------------------------------------------------- *)
(* Division.                                                                 *)
(* ------------------------------------------------------------------------- *)

let REAL_RAT_DIV_CONV =
  let pth = Miz3_inline.prove
   (`x / y = x * inv(y)`,
    ("@binding:calc_rat.ml:352:12:__miz3_local_15067:0", {miz|parameter x y be real;
(real_div:real->real->real) (x:real) (y:real) =
(real_mul:real->real->real) (x:real) ((real_inv:real->real) (y:real)) [1] by REWRITE_TAC [real_div];
|miz})) in
  GEN_REWRITE_CONV I [pth] THENC
  RAND_CONV REAL_RAT_INV_CONV THENC REAL_RAT_MUL_CONV;;

(* ------------------------------------------------------------------------- *)
(* Powers.                                                                   *)
(* ------------------------------------------------------------------------- *)

let REAL_RAT_POW_CONV =
  let pth = Miz3_inline.prove
   (`(x / y) pow n = (x pow n) / (y pow n)`,
    ("@binding:calc_rat.ml:363:12:__miz3_local_15496:0", {miz|parameter x y be real;
parameter n be num;
(real_pow:real->num->real)
((real_div:real->real->real) (x:real) (y:real))
(n:num) =
(real_div:real->real->real)
((real_pow:real->num->real) (x:real) (n:num))
((real_pow:real->num->real) (y:real) (n:num)) [1] by REWRITE_TAC [REAL_POW_DIV];
|miz})) in
  REAL_INT_POW_CONV ORELSEC
  (LAND_CONV REAL_INT_RAT_CONV THENC
   GEN_REWRITE_CONV I [pth] THENC
   BINOP_CONV REAL_INT_POW_CONV);;

(* ------------------------------------------------------------------------- *)
(* Max and min.                                                              *)
(* ------------------------------------------------------------------------- *)

let REAL_RAT_MAX_CONV =
  REWR_CONV real_max THENC
  RATOR_CONV(RATOR_CONV(RAND_CONV REAL_RAT_LE_CONV)) THENC
  GEN_REWRITE_CONV I [COND_CLAUSES];;

let REAL_RAT_MIN_CONV =
  REWR_CONV real_min THENC
  RATOR_CONV(RATOR_CONV(RAND_CONV REAL_RAT_LE_CONV)) THENC
  GEN_REWRITE_CONV I [COND_CLAUSES];;

(* ------------------------------------------------------------------------- *)
(* Everything.                                                               *)
(* ------------------------------------------------------------------------- *)

let real_rat_red_conv_list =
  [`x <= y`,REAL_RAT_LE_CONV;
   `x < y`,REAL_RAT_LT_CONV;
   `x >= y`,REAL_RAT_GE_CONV;
   `x > y`,REAL_RAT_GT_CONV;
   `x:real = y`,REAL_RAT_EQ_CONV;
   `--x`,CHANGED_CONV REAL_RAT_NEG_CONV;
   `real_sgn(x)`,REAL_RAT_SGN_CONV;
   `abs(x)`,REAL_RAT_ABS_CONV;
   `inv(x)`,REAL_RAT_INV_CONV;
   `x + y`,REAL_RAT_ADD_CONV;
   `x - y`,REAL_RAT_SUB_CONV;
   `x * y`,REAL_RAT_MUL_CONV;
   `x / y`,CHANGED_CONV REAL_RAT_DIV_CONV;
   `x pow n`,REAL_RAT_POW_CONV;
   `max x y`,REAL_RAT_MAX_CONV;
   `min x y`,REAL_RAT_MIN_CONV];;

let REAL_RAT_RED_CONV =
  let gconv_net = itlist (uncurry net_of_conv) real_rat_red_conv_list
    (basic_net()) in
  REWRITES_CONV gconv_net;;

let REAL_RAT_REDUCE_CONV = DEPTH_CONV REAL_RAT_RED_CONV;;

let real_rat_compute_add_convs =
  let convlist = map (fun pat,the_conv ->
    let c,args = strip_comb pat in (c,length args,the_conv))
    real_rat_red_conv_list in
  fun (compset:Compute.compset) ->
    itlist (fun newc () -> Compute.add_conv newc compset) convlist ();;

let REAL_RAT_COMPUTE_CONV =
  let cs = Compute.bool_compset () in
  Compute.set_skip cs `COND: bool -> A -> A -> A` (Some 1);
  real_rat_compute_add_convs cs;
  Compute.WEAK_CBV_CONV cs;;

(* ------------------------------------------------------------------------- *)
(* Real normalizer dealing with rational constants.                          *)
(* ------------------------------------------------------------------------- *)

let REAL_POLY_NEG_CONV,REAL_POLY_ADD_CONV,REAL_POLY_SUB_CONV,
    REAL_POLY_MUL_CONV,REAL_POLY_POW_CONV,REAL_POLY_CONV =
  SEMIRING_NORMALIZERS_CONV REAL_POLY_CLAUSES REAL_POLY_NEG_CLAUSES
   (is_ratconst,
    REAL_RAT_ADD_CONV,REAL_RAT_MUL_CONV,REAL_RAT_POW_CONV)
   (<);;

(* ------------------------------------------------------------------------- *)
(* Extend normalizer to handle "inv" and division by rational constants, and *)
(* normalize inside nested "max", "min" and "abs" terms.                     *)
(* ------------------------------------------------------------------------- *)

let REAL_POLY_CONV =
  let neg_tm = `(--):real->real`
  and inv_tm = `inv:real->real`
  and add_tm = `(+):real->real->real`
  and sub_tm = `(-):real->real->real`
  and mul_tm = `(*):real->real->real`
  and div_tm = `(/):real->real->real`
  and pow_tm = `(pow):real->num->real`
  and abs_tm = `abs:real->real`
  and max_tm = `max:real->real->real`
  and min_tm = `min:real->real->real`
  and div_conv = REWR_CONV real_div in
  let rec REAL_POLY_CONV tm =
    if not(is_comb tm) || is_ratconst tm then REFL tm else
    let lop,r = dest_comb tm in
    if lop = neg_tm then
      let th1 = AP_TERM lop (REAL_POLY_CONV r) in
      TRANS th1 (REAL_POLY_NEG_CONV (rand(concl th1)))
    else if lop = inv_tm then
      let th1 = AP_TERM lop (REAL_POLY_CONV r) in
      TRANS th1 (TRY_CONV REAL_RAT_INV_CONV (rand(concl th1)))
    else if lop = abs_tm then
      AP_TERM lop (REAL_POLY_CONV r)
    else if not(is_comb lop) then REFL tm else
    let op,l = dest_comb lop in
    if op = pow_tm then
      let th1 = AP_THM (AP_TERM op (REAL_POLY_CONV l)) r in
      TRANS th1 (TRY_CONV REAL_POLY_POW_CONV (rand(concl th1)))
    else if op = add_tm || op = mul_tm || op = sub_tm then
      let th1 = MK_COMB(AP_TERM op (REAL_POLY_CONV l),
                        REAL_POLY_CONV r) in
      let fn = if op = add_tm then REAL_POLY_ADD_CONV
               else if op = mul_tm then REAL_POLY_MUL_CONV
               else REAL_POLY_SUB_CONV in
      TRANS th1 (fn (rand(concl th1)))
    else if op = div_tm then
      let th1 = div_conv tm in
      TRANS th1 (REAL_POLY_CONV (rand(concl th1)))
    else if op = min_tm || op = max_tm then
      MK_COMB(AP_TERM op (REAL_POLY_CONV l),REAL_POLY_CONV r)
    else REFL tm in
  REAL_POLY_CONV;;

(* ------------------------------------------------------------------------- *)
(* Basic ring and ideal conversions.                                         *)
(* ------------------------------------------------------------------------- *)

let REAL_RING,real_ideal_cofactors =
  let REAL_INTEGRAL = Miz3_inline.prove
   (`(!x. &0 * x = &0) /\
     (!x y z. (x + y = x + z) <=> (y = z)) /\
     (!w x y z. (w * y + x * z = w * z + x * y) <=> (w = x) \/ (y = z))`,
    ("@binding:calc_rat.ml:491:22:__miz3_local_20573:0", {miz|(forall (x :real). &0 * (x :real) = &0) /\
(forall (x :real) y z. (x :real) + y = (x :real) + z <=> y = z) /\
(forall w (x :real) y z.
     w * y + (x :real) * z = w * z + (x :real) * y <=>
     w = (x :real) \/ y = z)
proof
  (forall x. &0 * x - &0 = &0) /\
  (forall x y z. (x + y) - (x + z) = &0 <=> y - z = &0) /\
  (forall w x y z.
       (w * y + x * z) - (w * z + x * y) = &0 <=>
       w - x = &0 \/ y - z = &0) [sufficient] by (REWRITE_TAC [GSYM REAL_ENTIRE] THEN REAL_ARITH_TAC);
qed by ONCE_REWRITE_TAC [GSYM REAL_SUB_0], sufficient;
|miz}))
  and REAL_RABINOWITSCH = Miz3_inline.prove
   (`!x y:real. ~(x = y) <=> ?z. (x - y) * z = &1`,
    ("@binding:calc_rat.ml:500:26:__miz3_local_21002:0", {miz|forall x y. ~(x = y) <=> (exists z. (x - y) * z = &1)
proof
  let x y be real;
  ~(x - y = &0) <=> (exists z. (x - y) * z = &1) [sufficient] by MESON_TAC
    [REAL_MUL_RINV; REAL_MUL_LZERO; REAL_ARITH `~(&1 = &0)`];
qed by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM REAL_SUB_0], sufficient;
|miz}))
  and init = GEN_REWRITE_CONV ONCE_DEPTH_CONV [DECIMAL]
  and real_ty = `:real` in
  let pure,ideal =
    RING_AND_IDEAL_CONV
        (rat_of_term,term_of_rat,REAL_RAT_EQ_CONV,
         `(--):real->real`,`(+):real->real->real`,`(-):real->real->real`,
         `(inv):real->real`,`(*):real->real->real`,`(/):real->real->real`,
         `(pow):real->num->real`,
         REAL_INTEGRAL,REAL_RABINOWITSCH,REAL_POLY_CONV) in
  (fun tm -> let th = init tm in EQ_MP (SYM th) (pure(rand(concl th)))),
  (fun tms tm -> if forall (fun t -> type_of t = real_ty) (tm::tms)
                 then ideal tms tm
                 else failwith
                   "real_ideal_cofactors: not all terms have type :real");;

(* ------------------------------------------------------------------------- *)
(* Conversion for ideal membership.                                          *)
(* ------------------------------------------------------------------------- *)

let REAL_IDEAL_CONV =
  let mk_add = mk_binop `( + ):real->real->real`
  and mk_mul = mk_binop `( * ):real->real->real` in
  fun tms tm ->
    let cfs = real_ideal_cofactors tms tm in
    let tm' = end_itlist mk_add (map2 mk_mul cfs tms) in
    let th = REAL_POLY_CONV tm and th' = REAL_POLY_CONV tm' in
    TRANS th (SYM th');;

(* ------------------------------------------------------------------------- *)
(* Further specialize GEN_REAL_ARITH and REAL_ARITH (final versions).        *)
(* ------------------------------------------------------------------------- *)

let GEN_REAL_ARITH PROVER =
  GEN_REAL_ARITH
   (term_of_rat,
    REAL_RAT_EQ_CONV,REAL_RAT_GE_CONV,REAL_RAT_GT_CONV,
    REAL_POLY_CONV,REAL_POLY_NEG_CONV,REAL_POLY_ADD_CONV,REAL_POLY_MUL_CONV,
    PROVER);;

let REAL_ARITH =
  let init = GEN_REWRITE_CONV ONCE_DEPTH_CONV [DECIMAL]
  and pure = GEN_REAL_ARITH REAL_LINEAR_PROVER in
  fun tm ->
    try
      let th = init tm in EQ_MP (SYM th) (pure(rand(concl th)))
    with Failure m ->
      failwith ("REAL_ARITH `" ^ (string_of_term tm) ^ "`: " ^ m);;

let REAL_ARITH_TAC = CONV_TAC REAL_ARITH;;

let ASM_REAL_ARITH_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (not o is_forall o concl))) THEN
  REAL_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* A few handy equivalential forms of transitivity.                          *)
(* ------------------------------------------------------------------------- *)

let REAL_LE_TRANS_LE = Miz3_inline.prove
 (`!x y:real. x <= y <=> (!z. y <= z ==> x <= z)`,
  ("@binding:calc_rat.ml:563:4:REAL_LE_TRANS_LE:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) (x:real) (y:real) =
    (!(z:real).
         (real_le:real->real->bool) (y:real) (z:real)
         ==> (real_le:real->real->bool) (x:real) (z:real)) [1] by MESON_TAC [REAL_LE_TRANS; REAL_LE_REFL];
|miz}));;

let REAL_LE_TRANS_LTE = Miz3_inline.prove
 (`!x y:real. x <= y <=> (!z. y < z ==> x <= z)`,
  ("@binding:calc_rat.ml:567:4:REAL_LE_TRANS_LTE:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) (x:real) (y:real) =
    (!(z:real).
         (real_lt:real->real->bool) (y:real) (z:real)
         ==> (real_le:real->real->bool) (x:real) (z:real)) [1]
proof
  !(y:real) (x:real).
      (real_le:real->real->bool) (x:real) (y:real) =
      (!(z:real).
           (real_lt:real->real->bool) (y:real) (z:real)
           ==> (real_le:real->real->bool) (x:real) (z:real)) [2]
  proof
    let y x be real;
    (real_le:real->real->bool) (x:real) (y:real)
    ==> (!(z:real).
             (real_lt:real->real->bool) (y:real) (z:real)
             ==> (real_le:real->real->bool) (x:real) (z:real)) [3]
      by REAL_ARITH_TAC;
    ((real_lt:real->real->bool) (y:real)
    ((real_add:real->real->real) (y:real)
    ((real_div:real->real->real)
    ((real_sub:real->real->real) (x:real) (y:real))
    ((real_of_num:num->real)2)))
    ==> (real_le:real->real->bool) (x:real)
     ((real_add:real->real->real) (y:real)
     ((real_div:real->real->real)
      ((real_sub:real->real->real) (x:real) (y:real))
     ((real_of_num:num->real)2))))
    ==> (real_le:real->real->bool) (x:real) (y:real) [4]
      by REAL_ARITH_TAC;
    (!(z:real).
         (real_lt:real->real->bool) (y:real) (z:real)
         ==> (real_le:real->real->bool) (x:real) (z:real))
    ==> (real_le:real->real->bool) (x:real) (y:real) [5]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "y + (x - y) / &2")))),4;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let REAL_LE_TRANS_LT = Miz3_inline.prove
 (`!x y:real. x <= y <=> (!z. y < z ==> x < z)`,
  ("@binding:calc_rat.ml:572:4:REAL_LE_TRANS_LT:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) (x:real) (y:real) =
    (!(z:real).
         (real_lt:real->real->bool) (y:real) (z:real)
         ==> (real_lt:real->real->bool) (x:real) (z:real)) [1]
proof
  !(y:real) (x:real).
      (real_le:real->real->bool) (x:real) (y:real) =
      (!(z:real).
           (real_lt:real->real->bool) (y:real) (z:real)
           ==> (real_lt:real->real->bool) (x:real) (z:real)) [2]
  proof
    let y x be real;
    (real_le:real->real->bool) (x:real) (y:real)
    ==> (!(z:real).
             (real_lt:real->real->bool) (y:real) (z:real)
             ==> (real_lt:real->real->bool) (x:real) (z:real)) [3]
      by REAL_ARITH_TAC;
    ((real_lt:real->real->bool) (y:real)
    ((real_add:real->real->real) (y:real)
    ((real_div:real->real->real)
    ((real_sub:real->real->real) (x:real) (y:real))
    ((real_of_num:num->real)2)))
    ==> (real_lt:real->real->bool) (x:real)
     ((real_add:real->real->real) (y:real)
     ((real_div:real->real->real)
      ((real_sub:real->real->real) (x:real) (y:real))
     ((real_of_num:num->real)2))))
    ==> (real_le:real->real->bool) (x:real) (y:real) [4]
      by REAL_ARITH_TAC;
    (!(z:real).
         (real_lt:real->real->bool) (y:real) (z:real)
         ==> (real_lt:real->real->bool) (x:real) (z:real))
    ==> (real_le:real->real->bool) (x:real) (y:real) [5]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "y + (x - y) / &2")))),4;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A simple "field" rule.                                                    *)
(* ------------------------------------------------------------------------- *)

let REAL_FIELD =
  let norm_net =
    itlist (net_of_thm false o SPEC_ALL)
     [FORALL_SIMP; EXISTS_SIMP; real_div; REAL_INV_INV; REAL_INV_MUL;
      REAL_POW_ADD]
    (net_of_conv
      `inv((x:real) pow n)`
      (REWR_CONV(GSYM REAL_POW_INV) o check (is_numeral o rand o rand))
      empty_net)
  and easy_nz_conv =
    LAND_CONV
     (GEN_REWRITE_CONV TRY_CONV [MESON[REAL_POW_EQ_0; REAL_OF_NUM_EQ]
       `~(x pow n = &0) <=>
        ~((x:real) = &0) \/ (&n = &0) \/ ~(x pow n = &0)`]) THENC
    TRY_CONV(LAND_CONV REAL_RAT_REDUCE_CONV THENC
             GEN_REWRITE_CONV I [TAUT `(T ==> p) <=> p`]) in
  let prenex_conv =
    TOP_DEPTH_CONV BETA_CONV THENC
    NUM_REDUCE_CONV THENC
    TOP_DEPTH_CONV(REWRITES_CONV norm_net) THENC
    NNFC_CONV THENC DEPTH_BINOP_CONV `(/\)` CONDS_CELIM_CONV THENC
    PRENEX_CONV THENC
    ONCE_REWRITE_CONV[REAL_ARITH `x < y <=> x < y /\ ~(x = y)`]
  and setup_conv = NNF_CONV THENC WEAK_CNF_CONV THENC CONJ_CANON_CONV
  and core_rule t = try REAL_RING t with Failure _ -> REAL_ARITH t
  and is_inv =
    let inv_tm = `inv:real->real`
    and is_div = is_binop `(/):real->real->real` in
    fun tm -> (is_div tm || (is_comb tm && rator tm = inv_tm)) &&
              not(is_ratconst(rand tm)) in
  let BASIC_REAL_FIELD tm =
    let is_freeinv t = is_inv t && free_in t tm in
    let itms = setify(map rand (find_terms is_freeinv tm)) in
    let hyps = map
     (fun t -> CONV_RULE easy_nz_conv (SPEC t REAL_MUL_RINV)) itms in
    let tm' = itlist (fun th t -> mk_imp(concl th,t)) hyps tm in
    let th1 = setup_conv tm' in
    let cjs = conjuncts(rand(concl th1)) in
    let ths = map core_rule cjs in
    let th2 = EQ_MP (SYM th1) (end_itlist CONJ ths) in
    rev_itlist (C MP) hyps th2 in
  fun tm ->
    let th0 = prenex_conv tm in
    let tm0 = rand(concl th0) in
    let avs,bod = strip_forall tm0 in
    let th1 = setup_conv bod in
    let ths = map BASIC_REAL_FIELD (conjuncts(rand(concl th1))) in
    EQ_MP (SYM th0) (GENL avs (EQ_MP (SYM th1) (end_itlist CONJ ths)));;

(* ------------------------------------------------------------------------- *)
(* Useful monotone mappings between R and (-1,1)                             *)
(* ------------------------------------------------------------------------- *)

let REAL_SHRINK_RANGE = Miz3_inline.prove
 (`!x. abs(x / (&1 + abs x)) < &1`,
  ("@binding:calc_rat.ml:634:4:REAL_SHRINK_RANGE:0", {miz|!(x:real).
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_div:real->real->real) (x:real)
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((real_abs:real->real) (x:real)))))
    ((real_of_num:num->real)1) [1]
proof
  let x be real;
  (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
  ((real_mul:real->real->real) ((real_of_num:num->real)1)
  ((real_add:real->real->real) ((real_of_num:num->real)1)
  ((real_abs:real->real) (x:real)))) [2] by REAL_ARITH_TAC;
  (real_lt:real->real->bool)
  ((real_div:real->real->real) ((real_abs:real->real) (x:real))
  ((real_add:real->real->real) ((real_of_num:num->real)1)
  ((real_abs:real->real) (x:real))))
  ((real_of_num:num->real)1) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_LT_LDIV_EQ; REAL_ARITH (parse_term "&0 < &1 + abs x")]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ABS_DIV; REAL_ARITH (parse_term "abs(&1 + abs x) = &1 + abs x")]),3;
|miz}));;

let REAL_SHRINK_LT = Miz3_inline.prove
 (`!x y. x / (&1 + abs x) < y / (&1 + abs y) <=> x < y`,
  ("@binding:calc_rat.ml:641:4:REAL_SHRINK_LT:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool)
    ((real_div:real->real->real) (x:real)
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((real_abs:real->real) (x:real))))
    ((real_div:real->real->real) (y:real)
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((real_abs:real->real) (y:real)))) =
    (real_lt:real->real->bool) (x:real) (y:real) [1]
proof
  let x y be real;
  !(x:real) (y:real).
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_div:real->real->real) (x:real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (x:real)))))
      ((real_abs:real->real)
      ((real_div:real->real->real) (y:real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (y:real))))) =
      (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
      ((real_abs:real->real) (y:real)) [2]
  proof
    let x y be real;
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((real_abs:real->real) (x:real))
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((real_abs:real->real) (y:real))))
    ((real_mul:real->real->real) ((real_abs:real->real) (y:real))
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((real_abs:real->real) (x:real)))) =
    (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_abs:real->real) (y:real)) [3] by REAL_ARITH_TAC;
    (real_lt:real->real->bool)
    ((real_div:real->real->real)
     ((real_mul:real->real->real) ((real_abs:real->real) (x:real))
     ((real_add:real->real->real) ((real_of_num:num->real)1)
     ((real_abs:real->real) (y:real))))
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((real_abs:real->real) (x:real))))
    ((real_abs:real->real) (y:real)) =
    (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_abs:real->real) (y:real)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_LT_LDIV_EQ; REAL_ARITH (parse_term "&0 < &1 + abs x")]),3;
    (real_lt:real->real->bool)
    ((real_mul:real->real->real)
     ((real_div:real->real->real) ((real_abs:real->real) (x:real))
     ((real_add:real->real->real) ((real_of_num:num->real)1)
     ((real_abs:real->real) (x:real))))
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((real_abs:real->real) (y:real))))
    ((real_abs:real->real) (y:real)) =
    (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_abs:real->real) (y:real)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "a / b * c:real = (a * c) / b")]),4;
    (real_lt:real->real->bool)
    ((real_div:real->real->real) ((real_abs:real->real) (x:real))
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((real_abs:real->real) (x:real))))
    ((real_div:real->real->real) ((real_abs:real->real) (y:real))
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((real_abs:real->real) (y:real)))) =
    (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_abs:real->real) (y:real)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_LT_RDIV_EQ; REAL_ARITH (parse_term "&0 < &1 + abs x")]),5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ABS_DIV; REAL_ARITH (parse_term "abs(&1 + abs x) = &1 + abs x")]),6;
  !(x:real) (y:real).
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_div:real->real->real) (x:real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (x:real)))))
      ((real_abs:real->real)
      ((real_div:real->real->real) (y:real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (y:real))))) =
      (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
      ((real_abs:real->real) (y:real)) /\
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_div:real->real->real) (y:real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (y:real)))))
      ((real_abs:real->real)
      ((real_div:real->real->real) (x:real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (x:real))))) =
      (real_lt:real->real->bool) ((real_abs:real->real) (y:real))
      ((real_abs:real->real) (x:real)) [7] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [MESON [] (parse_term "(!x y. P x y /\\ P y x) <=> (!x y. P x y)")]),2;
  (real_lt:real->real->bool)
  ((real_abs:real->real)
  ((real_div:real->real->real) (x:real)
  ((real_add:real->real->real) ((real_of_num:num->real)1)
  ((real_abs:real->real) (x:real)))))
  ((real_abs:real->real)
  ((real_div:real->real->real) (y:real)
  ((real_add:real->real->real) ((real_of_num:num->real)1)
  ((real_abs:real->real) (y:real))))) =
  (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
  ((real_abs:real->real) (y:real)) /\
  (real_lt:real->real->bool)
  ((real_abs:real->real)
  ((real_div:real->real->real) (y:real)
  ((real_add:real->real->real) ((real_of_num:num->real)1)
  ((real_abs:real->real) (y:real)))))
  ((real_abs:real->real)
  ((real_div:real->real->real) (x:real)
  ((real_add:real->real->real) ((real_of_num:num->real)1)
  ((real_abs:real->real) (x:real))))) =
  (real_lt:real->real->bool) ((real_abs:real->real) (y:real))
  ((real_abs:real->real) (x:real)) [8] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun t -> SPEC_TAC (t, t))
  [parse_term "y:real"; parse_term "x:real"]),7;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (x:real)
  ((real_add:real->real->real) ((real_of_num:num->real)1)
  ((real_abs:real->real) (x:real)))) =
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (y:real)
  ((real_add:real->real->real) ((real_of_num:num->real)1)
  ((real_abs:real->real) (y:real)))) =
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
  (real_lt:real->real->bool)
  ((real_abs:real->real)
  ((real_div:real->real->real) (x:real)
  ((real_add:real->real->real) ((real_of_num:num->real)1)
  ((real_abs:real->real) (x:real)))))
  ((real_abs:real->real)
  ((real_div:real->real->real) (y:real)
  ((real_add:real->real->real) ((real_of_num:num->real)1)
  ((real_abs:real->real) (y:real))))) =
  (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
  ((real_abs:real->real) (y:real)) /\
  (real_lt:real->real->bool)
  ((real_abs:real->real)
  ((real_div:real->real->real) (y:real)
  ((real_add:real->real->real) ((real_of_num:num->real)1)
  ((real_abs:real->real) (y:real)))))
  ((real_abs:real->real)
  ((real_div:real->real->real) (x:real)
  ((real_add:real->real->real) ((real_of_num:num->real)1)
  ((real_abs:real->real) (x:real))))) =
  (real_lt:real->real->bool) ((real_abs:real->real) (y:real))
  ((real_abs:real->real) (x:real)) [9] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [REAL_LT_RDIV_EQ;
  REAL_ARITH (parse_term "&0 < &1 + abs x");
  REAL_MUL_LZERO]),8;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "(&0 < x' <=> &0 < x) /\\ (&0 < y' <=> &0 < y) /\\\n    (abs x' < abs y' <=> abs x < abs y) /\\ (abs y' < abs x' <=> abs y < abs x)\n    ==> (x' < y' <=> x < y)"))),9;
|miz}));;

let REAL_SHRINK_LE = Miz3_inline.prove
 (`!x y. x / (&1 + abs x) <= y / (&1 + abs y) <=> x <= y`,
  ("@binding:calc_rat.ml:657:4:REAL_SHRINK_LE:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool)
    ((real_div:real->real->real) (x:real)
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((real_abs:real->real) (x:real))))
    ((real_div:real->real->real) (y:real)
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((real_abs:real->real) (y:real)))) =
    (real_le:real->real->bool) (x:real) (y:real) [1] by REWRITE_TAC [GSYM REAL_NOT_LT; REAL_SHRINK_LT];
|miz}));;

let REAL_SHRINK_EQ = Miz3_inline.prove
 (`!x y. x / (&1 + abs x) = y / (&1 + abs y) <=> x = y`,
  ("@binding:calc_rat.ml:661:4:REAL_SHRINK_EQ:0", {miz|!(x:real) (y:real).
    ((real_div:real->real->real) (x:real)
     ((real_add:real->real->real) ((real_of_num:num->real)1)
     ((real_abs:real->real) (x:real))) =
     (real_div:real->real->real) (y:real)
     ((real_add:real->real->real) ((real_of_num:num->real)1)
     ((real_abs:real->real) (y:real)))) =
    (x:real) =
    (y:real) [1] by REWRITE_TAC [GSYM REAL_LE_ANTISYM; REAL_SHRINK_LE];
|miz}));;

let REAL_SHRINK_GALOIS = Miz3_inline.prove
 (`!x y. x / (&1 + abs x) = y <=> abs y < &1 /\ y / (&1 - abs y) = x`,
  ("@binding:calc_rat.ml:665:4:REAL_SHRINK_GALOIS:0", {miz|!(x:real) (y:real).
    ((real_div:real->real->real) (x:real)
     ((real_add:real->real->real) ((real_of_num:num->real)1)
     ((real_abs:real->real) (x:real))) =
     (y:real)) =
    ((real_lt:real->real->bool) ((real_abs:real->real) (y:real))
     ((real_of_num:num->real)1) /\
     (real_div:real->real->real) (y:real)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_abs:real->real) (y:real))) =
     (x:real)) [1]
proof
  !(y:real) (x:real).
      ((real_div:real->real->real) (x:real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_abs:real->real) (x:real))) =
       (y:real)) =
      ((real_lt:real->real->bool) ((real_abs:real->real) (y:real))
       ((real_of_num:num->real)1) /\
       (real_div:real->real->real) (y:real)
       ((real_sub:real->real->real) ((real_of_num:num->real)1)
       ((real_abs:real->real) (y:real))) =
       (x:real)) [2]
  proof
    let y x be real;
    (real_div:real->real->real) (x:real)
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((real_abs:real->real) (x:real))) =
    (y:real)
    ==> (real_lt:real->real->bool) ((real_abs:real->real) (y:real))
        ((real_of_num:num->real)1) /\
        (real_div:real->real->real) (y:real)
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_abs:real->real) (y:real))) =
        (x:real) [3]
    proof
      assume (real_div:real->real->real) (x:real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_abs:real->real) (x:real))) =
             (y:real) [4];
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (x:real)))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_div:real->real->real) ((real_abs:real->real) (x:real))
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (x:real))))) =
      (real_of_num:num->real)1 [5] by CONV_TAC REAL_FIELD;
      (real_mul:real->real->real)
      ((real_inv:real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (x:real))))
      ((real_inv:real->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_div:real->real->real) ((real_abs:real->real) (x:real))
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (x:real)))))) =
      (real_of_num:num->real)1 [6]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (REAL_FIELD (parse_term "x * y = &1 ==> inv x * inv y = &1"))),5;
      (real_mul:real->real->real) (x:real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       ((real_abs:real->real) (x:real))))
      ((real_inv:real->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_div:real->real->real) ((real_abs:real->real) (x:real))
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (x:real))))))) =
      (real_mul:real->real->real) (x:real) ((real_of_num:num->real)1) [7]
        by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),6;
      (real_div:real->real->real)
      ((real_div:real->real->real) (x:real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (x:real))))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_div:real->real->real) ((real_abs:real->real) (x:real))
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (x:real))))) =
      (x:real) [8]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "x * inv y * inv z = x * &1 ==> x / y / z = x"))),7;
      (real_div:real->real->real)
      ((real_div:real->real->real) (x:real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (x:real))))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real)
      ((real_div:real->real->real) (x:real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (x:real)))))) =
      (x:real) [9]
        by MIZ3_HOL_BRANCHES [] 1 (ASM_SIMP_TAC
  [REAL_ABS_DIV;
  REAL_ARITH (parse_term "abs(&1 + abs x) = &1 + abs x");
  REAL_ARITH (parse_term "abs y < &1 ==> abs(&1 - abs y) = &1 - abs y")]),8;
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_div:real->real->real) (x:real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (x:real)))))
      ((real_of_num:num->real)1) /\
      (real_div:real->real->real)
      ((real_div:real->real->real) (x:real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (x:real))))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real)
      ((real_div:real->real->real) (x:real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (x:real)))))) =
      (x:real) [10]
        by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [REAL_SHRINK_RANGE]),9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),4,10;
    (real_div:real->real->real) (y:real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1)
    ((real_abs:real->real) (y:real))) =
    (x:real)
    ==> (real_lt:real->real->bool) ((real_abs:real->real) (y:real))
        ((real_of_num:num->real)1)
    ==> (real_div:real->real->real) (x:real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_abs:real->real) (x:real))) =
        (y:real) [11]
    proof
      assume (real_div:real->real->real) (y:real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             ((real_abs:real->real) (y:real))) =
             (x:real) [12];
      assume (real_lt:real->real->bool)
             ((real_abs:real->real) (y:real))
             ((real_of_num:num->real)1) [13];
      (real_lt:real->real->bool) ((real_abs:real->real) (y:real))
      ((real_of_num:num->real)1)
      ==> (real_mul:real->real->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_abs:real->real) (y:real)))
          ((real_add:real->real->real) ((real_of_num:num->real)1)
          ((real_div:real->real->real) ((real_abs:real->real) (y:real))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_abs:real->real) (y:real))))) =
          (real_of_num:num->real)1 [14] by CONV_TAC REAL_FIELD;
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (y:real)))
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_div:real->real->real) ((real_abs:real->real) (y:real))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (y:real))))) =
      (real_of_num:num->real)1 [15]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (POP_ASSUM MP_TAC)),13,14;
      (real_mul:real->real->real)
      ((real_inv:real->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (y:real))))
      ((real_inv:real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_div:real->real->real) ((real_abs:real->real) (y:real))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (y:real)))))) =
      (real_of_num:num->real)1 [16]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (REAL_FIELD (parse_term "x * y = &1 ==> inv x * inv y = &1"))),13,15;
      (real_mul:real->real->real) (y:real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((real_sub:real->real->real) ((real_of_num:num->real)1)
       ((real_abs:real->real) (y:real))))
      ((real_inv:real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_div:real->real->real) ((real_abs:real->real) (y:real))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (y:real))))))) =
      (real_mul:real->real->real) (y:real) ((real_of_num:num->real)1) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),13,16;
      (real_div:real->real->real)
      ((real_div:real->real->real) (y:real)
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (y:real))))
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_div:real->real->real) ((real_abs:real->real) (y:real))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (y:real))))) =
      (y:real) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "x * inv y * inv z = x * &1 ==> x / y / z = x"))),13,17;
      (real_div:real->real->real)
      ((real_div:real->real->real) (y:real)
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (y:real))))
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real)
      ((real_div:real->real->real) (y:real)
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_abs:real->real) (y:real)))))) =
      (y:real) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [REAL_ABS_DIV;
  REAL_ARITH (parse_term "abs(&1 + abs x) = &1 + abs x");
  REAL_ARITH (parse_term "abs y < &1 ==> abs(&1 - abs y) = &1 - abs y")]),13,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),13,12,19;
    (real_lt:real->real->bool) ((real_abs:real->real) (y:real))
    ((real_of_num:num->real)1) /\
    (real_div:real->real->real) (y:real)
    ((real_sub:real->real->real) ((real_of_num:num->real)1)
    ((real_abs:real->real) (y:real))) =
    (x:real)
    ==> (real_div:real->real->real) (x:real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_abs:real->real) (x:real))) =
        (y:real) [20] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),11;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,20;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let REAL_GROW_SHRINK = Miz3_inline.prove
 (`!x. x / (&1 + abs x) / (&1 - abs(x / (&1 + abs x))) = x`,
  ("@binding:calc_rat.ml:677:4:REAL_GROW_SHRINK:0", {miz|!(x:real).
    (real_div:real->real->real)
    ((real_div:real->real->real) (x:real)
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((real_abs:real->real) (x:real))))
    ((real_sub:real->real->real) ((real_of_num:num->real)1)
    ((real_abs:real->real)
    ((real_div:real->real->real) (x:real)
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((real_abs:real->real) (x:real)))))) =
    (x:real) [1] by MESON_TAC [REAL_SHRINK_GALOIS; REAL_SHRINK_RANGE];
|miz}));;

let REAL_SHRINK_GROW_EQ = Miz3_inline.prove
 (`!x. x / (&1 - abs x) / (&1 + abs(x / (&1 - abs x))) = x <=> abs x < &1`,
  ("@binding:calc_rat.ml:681:4:REAL_SHRINK_GROW_EQ:0", {miz|!(x:real).
    ((real_div:real->real->real)
     ((real_div:real->real->real) (x:real)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_abs:real->real) (x:real))))
     ((real_add:real->real->real) ((real_of_num:num->real)1)
     ((real_abs:real->real)
     ((real_div:real->real->real) (x:real)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_abs:real->real) (x:real)))))) =
     (x:real)) =
    (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1) [1] by MESON_TAC [REAL_SHRINK_GALOIS; REAL_SHRINK_RANGE];
|miz}));;

let REAL_SHRINK_GROW = Miz3_inline.prove
 (`!x. abs x < &1
       ==> x / (&1 - abs x) / (&1 + abs(x / (&1 - abs x))) = x`,
  ("@binding:calc_rat.ml:685:4:REAL_SHRINK_GROW:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1)
    ==> (real_div:real->real->real)
        ((real_div:real->real->real) (x:real)
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_abs:real->real) (x:real))))
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_abs:real->real)
        ((real_div:real->real->real) (x:real)
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_abs:real->real) (x:real)))))) =
        (x:real) [1] by REWRITE_TAC [REAL_SHRINK_GROW_EQ];
|miz}));;

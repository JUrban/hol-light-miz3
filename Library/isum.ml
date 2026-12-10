(* ========================================================================= *)
(* Define integer sums, with most theorems derived automatically.            *)
(* ========================================================================= *)

let ISUM_SUPPORT = Miz3_inline.prove
 (`!f s. isum (support (+) f s) f = isum s f`,
  ("@binding:Library/isum.ml:5:4:ISUM_SUPPORT:0", {miz|!(f:?142951->int) (s:?142951->bool).
    (isum:(?142951->bool)->(?142951->int)->int)
    ((support:(int->int->int)->(?142951->int)->(?142951->bool)->?142951->bool)
     (int_add:int->int->int)
     (f:?142951->int)
    (s:?142951->bool))
    (f:?142951->int) =
    (isum:(?142951->bool)->(?142951->int)->int) (s:?142951->bool)
    (f:?142951->int) [1] by REWRITE_TAC [isum; ITERATE_SUPPORT];
|miz}));;

let int_isum = Miz3_inline.prove
 (`!f:A->int s. real_of_int(isum s f) = sum s (\x. real_of_int(f x))`,
  ("@binding:Library/isum.ml:9:4:int_isum:0", {miz|!(f:A->int) (s:A->bool).
    (real_of_int:int->real)
    ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) =
    (sum:(A->bool)->(A->real)->real) (s:A->bool)
    (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A))) [1]
proof
  !(s:A->bool) (f:A->int).
      (real_of_int:int->real)
      ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) =
      (sum:(A->bool)->(A->real)->real) (s:A->bool)
      (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A))) [2]
  proof
    let s be A->bool;
    let f be A->int;
    {(x:A) | (x:A) IN (s:A->bool) /\
             ~((real_of_int:int->real) ((f:A->int) (x:A)) =
               (real_of_num:num->real)0)} =
    {(x:A) | (x:A) IN (s:A->bool) /\
             ~((f:A->int) (x:A) = (int_of_num:num->int)0)} [3]
      by REWRITE_TAC [GSYM int_of_num_th; GSYM int_eq];
    (support:(real->real->real)->(A->real)->(A->bool)->A->bool)
    (real_add:real->real->real)
    (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A)))
    (s:A->bool) =
    (support:(int->int->int)->(A->int)->(A->bool)->A->bool)
    (int_add:int->int->int)
    (f:A->int)
    (s:A->bool) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [support; NEUTRAL_REAL_ADD; NEUTRAL_INT_ADD]),3;
    (FINITE:(A->bool)->bool)
    ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
     (int_add:int->int->int)
     (f:A->int)
    (s:A->bool))
    ==> (real_of_int:int->real)
        ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
         (int_add:int->int->int)
         ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
          (int_add:int->int->int)
          (f:A->int)
         (s:A->bool))
        (f:A->int)) =
        (if (T:bool)
         then (iterate:(real->real->real)->(A->bool)->(A->real)->real)
              (real_add:real->real->real)
              ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
               (int_add:int->int->int)
               (f:A->int)
              (s:A->bool))
              (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A)))
         else (neutral:(real->real->real)->real)
              (real_add:real->real->real)) [5]
    proof
      assume (FINITE:(A->bool)->bool)
             ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
             (int_add:int->int->int)
             (f:A->int)
             (s:A->bool)) [6];
      (real_of_int:int->real)
      ((neutral:(int->int->int)->int) (int_add:int->int->int)) =
      (neutral:(real->real->real)->real) (real_add:real->real->real) /\
      (!(x:A) (s:A->bool).
           (real_of_int:int->real)
           ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
            (int_add:int->int->int)
            (s:A->bool)
           (f:A->int)) =
           (iterate:(real->real->real)->(A->bool)->(A->real)->real)
           (real_add:real->real->real)
           (s:A->bool)
           (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A))) /\
           ~((x:A) IN (s:A->bool)) /\
           (FINITE:(A->bool)->bool) (s:A->bool)
           ==> (real_of_int:int->real)
               ((int_add:int->int->int) ((f:A->int) (x:A))
               ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                (int_add:int->int->int)
                (s:A->bool)
               (f:A->int))) =
               (real_add:real->real->real)
               ((real_of_int:int->real) ((f:A->int) (x:A)))
               ((iterate:(real->real->real)->(A->bool)->(A->real)->real)
                (real_add:real->real->real)
                (s:A->bool)
               (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A))))) [7]
        by SIMP_TAC [NEUTRAL_INT_ADD; NEUTRAL_REAL_ADD; int_of_num_th; int_add_th];
      (real_of_int:int->real)
      ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
       (int_add:int->int->int)
       {}
      (f:A->int)) =
      (iterate:(real->real->real)->(A->bool)->(A->real)->real)
      (real_add:real->real->real)
      {}
      (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A))) /\
      (!(x:A) (s:A->bool).
           (real_of_int:int->real)
           ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
            (int_add:int->int->int)
            (s:A->bool)
           (f:A->int)) =
           (iterate:(real->real->real)->(A->bool)->(A->real)->real)
           (real_add:real->real->real)
           (s:A->bool)
           (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A))) /\
           ~((x:A) IN (s:A->bool)) /\
           (FINITE:(A->bool)->bool) (s:A->bool)
           ==> (real_of_int:int->real)
               ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                (int_add:int->int->int)
                ((x:A) INSERT (s:A->bool))
               (f:A->int)) =
               (iterate:(real->real->real)->(A->bool)->(A->real)->real)
               (real_add:real->real->real)
               ((x:A) INSERT (s:A->bool))
               (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A)))) [8]
        by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [ITERATE_CLAUSES; MONOIDAL_INT_ADD; MONOIDAL_REAL_ADD]),7;
      !(s:A->bool).
          (FINITE:(A->bool)->bool) (s:A->bool)
          ==> (real_of_int:int->real)
              ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
               (int_add:int->int->int)
               (s:A->bool)
              (f:A->int)) =
              (iterate:(real->real->real)->(A->bool)->(A->real)->real)
              (real_add:real->real->real)
              (s:A->bool)
              (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A))) [9]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),8;
      (FINITE:(A->bool)->bool)
      ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
       (int_add:int->int->int)
       (f:A->int)
      (s:A->bool))
      ==> (real_of_int:int->real)
          ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
           (int_add:int->int->int)
           ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
            (int_add:int->int->int)
            (f:A->int)
           (s:A->bool))
          (f:A->int)) =
          (iterate:(real->real->real)->(A->bool)->(A->real)->real)
          (real_add:real->real->real)
          ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
           (int_add:int->int->int)
           (f:A->int)
          (s:A->bool))
          (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A))) [10]
        by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "support(+) (f:A->int) s"), (parse_term "s:A->bool"))),9;
      (real_of_int:int->real)
      ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
       (int_add:int->int->int)
       ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
        (int_add:int->int->int)
        (f:A->int)
       (s:A->bool))
      (f:A->int)) =
      (iterate:(real->real->real)->(A->bool)->(A->real)->real)
      (real_add:real->real->real)
      ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
       (int_add:int->int->int)
       (f:A->int)
      (s:A->bool))
      (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A))) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,10;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NEUTRAL_REAL_ADD; NEUTRAL_INT_ADD; int_of_num_th]),6,11;
    ~(FINITE:(A->bool)->bool)
     ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
      (int_add:int->int->int)
      (f:A->int)
     (s:A->bool))
    ==> (real_of_int:int->real)
        ((neutral:(int->int->int)->int) (int_add:int->int->int)) =
        (if (F:bool)
         then (iterate:(real->real->real)->(A->bool)->(A->real)->real)
              (real_add:real->real->real)
              ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
               (int_add:int->int->int)
               (f:A->int)
              (s:A->bool))
              (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A)))
         else (neutral:(real->real->real)->real)
              (real_add:real->real->real)) [12]
    proof
      assume ~(FINITE:(A->bool)->bool)
             ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
             (int_add:int->int->int)
             (f:A->int)
             (s:A->bool)) [13];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [NEUTRAL_REAL_ADD; NEUTRAL_INT_ADD; int_of_num_th]),13;
    (real_of_int:int->real)
    (if (FINITE:(A->bool)->bool)
        ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
         (int_add:int->int->int)
         (f:A->int)
        (s:A->bool))
     then (iterate:(int->int->int)->(A->bool)->(A->int)->int)
          (int_add:int->int->int)
          ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
           (int_add:int->int->int)
           (f:A->int)
          (s:A->bool))
          (f:A->int)
     else (neutral:(int->int->int)->int) (int_add:int->int->int)) =
    (if (FINITE:(A->bool)->bool)
        ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
         (int_add:int->int->int)
         (f:A->int)
        (s:A->bool))
     then (iterate:(real->real->real)->(A->bool)->(A->real)->real)
          (real_add:real->real->real)
          ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
           (int_add:int->int->int)
           (f:A->int)
          (s:A->bool))
          (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A)))
     else (neutral:(real->real->real)->real)
          (real_add:real->real->real)) [14]
      by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),5,12;
    (real_of_int:int->real)
    (if (FINITE:(A->bool)->bool)
        ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
         (int_add:int->int->int)
         (f:A->int)
        (s:A->bool))
     then (iterate:(int->int->int)->(A->bool)->(A->int)->int)
          (int_add:int->int->int)
          ((support:(int->int->int)->(A->int)->(A->bool)->A->bool)
           (int_add:int->int->int)
           (f:A->int)
          (s:A->bool))
          (f:A->int)
     else (neutral:(int->int->int)->int) (int_add:int->int->int)) =
    (if (FINITE:(A->bool)->bool)
        ((support:(real->real->real)->(A->real)->(A->bool)->A->bool)
         (real_add:real->real->real)
         (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A)))
        (s:A->bool))
     then (iterate:(real->real->real)->(A->bool)->(A->real)->real)
          (real_add:real->real->real)
          ((support:(real->real->real)->(A->real)->(A->bool)->A->bool)
           (real_add:real->real->real)
           (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A)))
          (s:A->bool))
          (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A)))
     else (neutral:(real->real->real)->real)
          (real_add:real->real->real)) [15] by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term "support(+) (\\x:A. real_of_int(f x)) s = support(+) f s")
  SUBST1_TAC),4,14;
    (real_of_int:int->real)
    ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
     (int_add:int->int->int)
     (s:A->bool)
    (f:A->int)) =
    (iterate:(real->real->real)->(A->bool)->(A->real)->real)
    (real_add:real->real->real)
    (s:A->bool)
    (\(x:A). (real_of_int:int->real) ((f:A->int) (x:A))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]),15;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [sum; isum]),16;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Generalize INT_OF_REAL_THM for most common sum patterns.                  *)
(* ------------------------------------------------------------------------- *)

let INT_OF_REAL_THM =
  let dest = `real_of_int`
  and real_ty = `:real`
  and int_ty = `:int`
  and cond_th = Miz3_inline.prove
   (`real_of_int(if b then x else y) =
       if b then real_of_int x else real_of_int y`,
    ("@binding:Library/isum.ml:34:16:__miz3_local_1481:0", {miz|parameter b be bool;
parameter x y be int;
(real_of_int:int->real) (if (b:bool) then (x:int) else (y:int)) =
(if (b:bool)
 then (real_of_int:int->real) (x:int)
 else (real_of_int:int->real) (y:int)) [1]
proof
  (b:bool)
  ==> (real_of_int:int->real) (x:int) =
      (if (T:bool)
       then (real_of_int:int->real) (x:int)
       else (real_of_int:int->real) (y:int)) [2]
  proof
    assume (b:bool) [3];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC []),3;
  ~(b:bool)
  ==> (real_of_int:int->real) (y:int) =
      (if (F:bool)
       then (real_of_int:int->real) (x:int)
       else (real_of_int:int->real) (y:int)) [4]
  proof
    assume ~(b:bool) [5];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC []),5;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
|miz}))
  and compose_th = Miz3_inline.prove
   (`(\x. real_of_int((f o g) x)) = (\x. real_of_int(f x)) o g`,
    ("@binding:Library/isum.ml:38:19:__miz3_local_1636:0", {miz|parameter f be ?143044->int;
parameter g be ?143039->?143044;
(\(x:?143039).
     (real_of_int:int->real)
     (((f:?143044->int) o (g:?143039->?143044)) (x:?143039))) =
(\(x:?143044). (real_of_int:int->real) ((f:?143044->int) (x:?143044))) o
(g:?143039->?143044) [1] by REWRITE_TAC [o_DEF];
|miz})) in
  let thlist = map GSYM
   [int_eq; int_le; int_lt; int_ge; int_gt;
    int_of_num_th; int_neg_th; int_add_th; int_mul_th;
    int_sub_th; int_abs_th; int_max_th; int_min_th; int_pow_th;
    int_isum; GSYM BETA_THM; GSYM ETA_AX; compose_th; cond_th] in
  let REW_RULE = GEN_REWRITE_RULE REDEPTH_CONV thlist in
  let is_fun_into_real ty =
    try match dest_type ty with
          "fun",[s;t] when t = real_ty -> mk_fun_ty s int_ty
        | "real",[] -> int_ty
        | _ -> failwith ""
    with Failure _ -> ty in
  let int_of_real_ty ty =
    try match dest_type ty with
          "real",[] -> int_ty
        | "fun",[s;t] when t = real_ty -> mk_fun_ty s int_ty
        | _ -> ty
    with Failure _ -> ty in
  let int_tm_of_real_var v =
     let s,ty = dest_var v in
     let tys,rty = splitlist dest_fun_ty ty in
     if rty <> real_ty then v else
     let ity = itlist mk_fun_ty tys int_ty in
     let vs = map genvar tys in
     list_mk_abs(vs,mk_comb(dest,list_mk_comb(mk_var(s,ity),vs))) in
  let int_of_real_var v =
     let s,ty = dest_var v in
     let tys,rty = splitlist dest_fun_ty ty in
     if rty <> real_ty then v else
     let ity = itlist mk_fun_ty tys int_ty in
     mk_var(s,ity) in
  let INT_OF_REAL_THM1 th =
    let newavs = subtract (frees (concl th)) (freesl (hyp th)) in
    let avs,bod = strip_forall(concl th) in
    let allavs = newavs@avs in
    let avs' = map int_tm_of_real_var allavs in
    let avs'' = map int_of_real_var avs in
    GENL avs'' (REW_RULE(SPECL avs' (GENL newavs th))) in
  let rec INT_OF_REAL_THM th =
    if is_conj(concl th) then CONJ (INT_OF_REAL_THM1 (CONJUNCT1 th))
                                   (INT_OF_REAL_THM1 (CONJUNCT2 th))
    else INT_OF_REAL_THM1 th in
  INT_OF_REAL_THM;;

(* ------------------------------------------------------------------------- *)
(* Apply it in all the cases where it works.                                 *)
(* ------------------------------------------------------------------------- *)

let CARD_EQ_ISUM = (Miz3_inline.theorem "@binding:Library/isum.ml:89:4:CARD_EQ_ISUM:0" {miz|!(s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (int_of_num:num->int)((CARD:(A->bool)->num) (s:A->bool)) =
        (isum:(A->bool)->(A->int)->int) (s:A->bool)
        (\(x:A). (int_of_num:num->int)1) [1] by ACCEPT_TAC (INT_OF_REAL_THM CARD_EQ_SUM);
|miz});;
let INT_SUB_POW = (Miz3_inline.theorem "@binding:Library/isum.ml:90:4:INT_SUB_POW:0" {miz|!(x:int) (y:int) (n:num).
    1 <= (n:num)
    ==> (int_sub:int->int->int)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_pow:int->num->int) (y:int) (n:num)) =
        (int_mul:int->int->int)
        ((int_sub:int->int->int) (x:int) (y:int))
        ((isum:(num->bool)->(num->int)->int) (0..(n:num) - 1)
        (\(i:num).
             (int_mul:int->int->int)
             ((int_pow:int->num->int) (x:int) (i:num))
             ((int_pow:int->num->int) (y:int) ((n:num) - 1 - (i:num))))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_POW);
|miz});;
let ISUM_0 = (Miz3_inline.theorem "@binding:Library/isum.ml:91:4:ISUM_0:0" {miz|!(s:A->bool).
    (isum:(A->bool)->(A->int)->int) (s:A->bool)
    (\(n:A). (int_of_num:num->int)0) =
    (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_0);
|miz});;
let ISUM_ABS = (Miz3_inline.theorem "@binding:Library/isum.ml:92:4:ISUM_ABS:0" {miz|!(f:A->int) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (int_le:int->int->bool)
        ((int_abs:int->int)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)))
        ((isum:(A->bool)->(A->int)->int) (s:A->bool)
        (\(x:A). (int_abs:int->int) ((f:A->int) (x:A)))) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_ABS);
|miz});;
let ISUM_ABS_BOUND = (Miz3_inline.theorem "@binding:Library/isum.ml:93:4:ISUM_ABS_BOUND:0" {miz|!(s:A->bool) (f:A->int) (b:int).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (int_le:int->int->bool)
             ((int_abs:int->int) ((f:A->int) (x:A)))
             (b:int))
    ==> (int_le:int->int->bool)
        ((int_abs:int->int)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)))
        ((int_mul:int->int->int)
         ((int_of_num:num->int)((CARD:(A->bool)->num) (s:A->bool)))
        (b:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_ABS_BOUND);
|miz});;
let ISUM_ABS_LE = (Miz3_inline.theorem "@binding:Library/isum.ml:94:4:ISUM_ABS_LE:0" {miz|!(f:A->int) (g:A->int) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (int_le:int->int->bool)
             ((int_abs:int->int) ((f:A->int) (x:A)))
             ((g:A->int) (x:A)))
    ==> (int_le:int->int->bool)
        ((int_abs:int->int)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)))
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (g:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_ABS_LE);
|miz});;
let ISUM_ABS_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:95:4:ISUM_ABS_NUMSEG:0" {miz|!(f:num->int) (m:num) (n:num).
    (int_le:int->int->bool)
    ((int_abs:int->int)
    ((isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (f:num->int)))
    ((isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (\(i:num). (int_abs:int->int) ((f:num->int) (i:num)))) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_ABS_NUMSEG);
|miz});;
let ISUM_ADD = (Miz3_inline.theorem "@binding:Library/isum.ml:96:4:ISUM_ADD:0" {miz|!(f:A->int) (g:A->int) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool)
        (\(x:A).
             (int_add:int->int->int) ((f:A->int) (x:A))
             ((g:A->int) (x:A))) =
        (int_add:int->int->int)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (g:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_ADD);
|miz});;
let ISUM_ADD_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:97:4:ISUM_ADD_NUMSEG:0" {miz|!(f:num->int) (g:num->int) (m:num) (n:num).
    (isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (\(i:num).
         (int_add:int->int->int) ((f:num->int) (i:num))
         ((g:num->int) (i:num))) =
    (int_add:int->int->int)
    ((isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (f:num->int))
    ((isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (g:num->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_ADD_NUMSEG);
|miz});;
let ISUM_ADD_SPLIT = (Miz3_inline.theorem "@binding:Library/isum.ml:98:4:ISUM_ADD_SPLIT:0" {miz|!(f:num->int) (m:num) (n:num) (p:num).
    (m:num) <= (n:num) + 1
    ==> (isum:(num->bool)->(num->int)->int)
        ((m:num)..(n:num) + (p:num))
        (f:num->int) =
        (int_add:int->int->int)
        ((isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int))
        ((isum:(num->bool)->(num->int)->int)
         ((n:num) + 1..(n:num) + (p:num))
        (f:num->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_ADD_SPLIT);
|miz});;
let ISUM_BIJECTION = (Miz3_inline.theorem "@binding:Library/isum.ml:99:4:ISUM_BIJECTION:0" {miz|!(f:A->int) (p:A->A) (s:A->bool).
    (!(x:A). (x:A) IN (s:A->bool) ==> (p:A->A) (x:A) IN (s:A->bool)) /\
    (!(y:A).
         (y:A) IN (s:A->bool)
         ==> (?!(x:A). (x:A) IN (s:A->bool) /\ (p:A->A) (x:A) = (y:A)))
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int) =
        (isum:(A->bool)->(A->int)->int) (s:A->bool)
        ((f:A->int) o (p:A->A)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_BIJECTION);
|miz});;
let ISUM_BOUND = (Miz3_inline.theorem "@binding:Library/isum.ml:100:4:ISUM_BOUND:0" {miz|!(s:A->bool) (f:A->int) (b:int).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (int_le:int->int->bool) ((f:A->int) (x:A)) (b:int))
    ==> (int_le:int->int->bool)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((int_mul:int->int->int)
         ((int_of_num:num->int)((CARD:(A->bool)->num) (s:A->bool)))
        (b:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_BOUND);
|miz});;
let ISUM_BOUND_LT = (Miz3_inline.theorem "@binding:Library/isum.ml:101:4:ISUM_BOUND_LT:0" {miz|!(s:A->bool) (f:A->int) (b:int).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (int_le:int->int->bool) ((f:A->int) (x:A)) (b:int)) /\
    (?(x:A).
         (x:A) IN (s:A->bool) /\
         (int_lt:int->int->bool) ((f:A->int) (x:A)) (b:int))
    ==> (int_lt:int->int->bool)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((int_mul:int->int->int)
         ((int_of_num:num->int)((CARD:(A->bool)->num) (s:A->bool)))
        (b:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_BOUND_LT);
|miz});;
let ISUM_BOUND_LT_ALL = (Miz3_inline.theorem "@binding:Library/isum.ml:102:4:ISUM_BOUND_LT_ALL:0" {miz|!(s:A->bool) (f:A->int) (b:int).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    ~((s:A->bool) = {}) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (int_lt:int->int->bool) ((f:A->int) (x:A)) (b:int))
    ==> (int_lt:int->int->bool)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((int_mul:int->int->int)
         ((int_of_num:num->int)((CARD:(A->bool)->num) (s:A->bool)))
        (b:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_BOUND_LT_ALL);
|miz});;
let ISUM_CASES = (Miz3_inline.theorem "@binding:Library/isum.ml:103:4:ISUM_CASES:0" {miz|!(s:A->bool) (P:A->bool) (f:A->int) (g:A->int).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool)
        (\(x:A).
             if (P:A->bool) (x:A)
             then (f:A->int) (x:A)
             else (g:A->int) (x:A)) =
        (int_add:int->int->int)
        ((isum:(A->bool)->(A->int)->int)
         {(x:A) | (x:A) IN (s:A->bool) /\ (P:A->bool) (x:A)}
        (f:A->int))
        ((isum:(A->bool)->(A->int)->int)
         {(x:A) | (x:A) IN (s:A->bool) /\ ~(P:A->bool) (x:A)}
        (g:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_CASES);
|miz});;
let ISUM_CLAUSES_LEFT = (Miz3_inline.theorem "@binding:Library/isum.ml:104:4:ISUM_CLAUSES_LEFT:0" {miz|!(f:num->int) (m:num) (n:num).
    (m:num) <= (n:num)
    ==> (isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int) =
        (int_add:int->int->int) ((f:num->int) (m:num))
        ((isum:(num->bool)->(num->int)->int) ((m:num) + 1..(n:num))
        (f:num->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_CLAUSES_LEFT);
|miz});;
let ISUM_CLAUSES_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:105:4:ISUM_CLAUSES_NUMSEG:0" {miz|parameter f be num->int;
(!(m:num).
     (isum:(num->bool)->(num->int)->int) ((m:num)..0) (f:num->int) =
     (if (m:num) = 0 then (f:num->int) 0 else (int_of_num:num->int)0)) /\
(!(m:num) (n:num).
     (isum:(num->bool)->(num->int)->int)
     ((m:num)..(SUC:num->num) (n:num))
     (f:num->int) =
     (if (m:num) <= (SUC:num->num) (n:num)
      then (int_add:int->int->int)
           ((isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
           (f:num->int))
           ((f:num->int) ((SUC:num->num) (n:num)))
      else (isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
           (f:num->int))) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_CLAUSES_NUMSEG);
|miz});;
let ISUM_CLAUSES_RIGHT = (Miz3_inline.theorem "@binding:Library/isum.ml:106:4:ISUM_CLAUSES_RIGHT:0" {miz|!(f:num->int) (m:num) (n:num).
    0 < (n:num) /\ (m:num) <= (n:num)
    ==> (isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int) =
        (int_add:int->int->int)
        ((isum:(num->bool)->(num->int)->int) ((m:num)..(n:num) - 1)
        (f:num->int))
        ((f:num->int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_CLAUSES_RIGHT);
|miz});;
let ISUM_COMBINE_L = (Miz3_inline.theorem "@binding:Library/isum.ml:107:4:ISUM_COMBINE_L:0" {miz|!(f:num->int) (m:num) (n:num) (p:num).
    0 < (n:num) /\ (m:num) <= (n:num) /\ (n:num) <= (p:num) + 1
    ==> (int_add:int->int->int)
        ((isum:(num->bool)->(num->int)->int) ((m:num)..(n:num) - 1)
        (f:num->int))
        ((isum:(num->bool)->(num->int)->int) ((n:num)..(p:num))
        (f:num->int)) =
        (isum:(num->bool)->(num->int)->int) ((m:num)..(p:num))
        (f:num->int) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_COMBINE_L);
|miz});;
let ISUM_COMBINE_R = (Miz3_inline.theorem "@binding:Library/isum.ml:108:4:ISUM_COMBINE_R:0" {miz|!(f:num->int) (m:num) (n:num) (p:num).
    (m:num) <= (n:num) + 1 /\ (n:num) <= (p:num)
    ==> (int_add:int->int->int)
        ((isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int))
        ((isum:(num->bool)->(num->int)->int) ((n:num) + 1..(p:num))
        (f:num->int)) =
        (isum:(num->bool)->(num->int)->int) ((m:num)..(p:num))
        (f:num->int) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_COMBINE_R);
|miz});;
let ISUM_CONST = (Miz3_inline.theorem "@binding:Library/isum.ml:109:4:ISUM_CONST:0" {miz|!(c:int) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool) (\(n:A). (c:int)) =
        (int_mul:int->int->int)
        ((int_of_num:num->int)((CARD:(A->bool)->num) (s:A->bool)))
        (c:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_CONST);
|miz});;
let ISUM_CONST_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:110:4:ISUM_CONST_NUMSEG:0" {miz|!(c:int) (m:num) (n:num).
    (isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (\(n:num). (c:int)) =
    (int_mul:int->int->int)
    ((int_of_num:num->int)(((n:num) + 1) - (m:num)))
    (c:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_CONST_NUMSEG);
|miz});;
let ISUM_DELETE = (Miz3_inline.theorem "@binding:Library/isum.ml:111:4:ISUM_DELETE:0" {miz|!(f:A->int) (s:A->bool) (a:A).
    (FINITE:(A->bool)->bool) (s:A->bool) /\ (a:A) IN (s:A->bool)
    ==> (isum:(A->bool)->(A->int)->int) ((s:A->bool) DELETE (a:A))
        (f:A->int) =
        (int_sub:int->int->int)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((f:A->int) (a:A)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_DELETE);
|miz});;
let ISUM_DELETE_CASES = (Miz3_inline.theorem "@binding:Library/isum.ml:112:4:ISUM_DELETE_CASES:0" {miz|!(f:A->int) (s:A->bool) (a:A).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (isum:(A->bool)->(A->int)->int) ((s:A->bool) DELETE (a:A))
        (f:A->int) =
        (if (a:A) IN (s:A->bool)
         then (int_sub:int->int->int)
              ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
              ((f:A->int) (a:A))
         else (isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_DELETE_CASES);
|miz});;
let ISUM_DELTA = (Miz3_inline.theorem "@binding:Library/isum.ml:113:4:ISUM_DELTA:0" {miz|parameter b be int;
!(s:A->bool) (a:A).
    (isum:(A->bool)->(A->int)->int) (s:A->bool)
    (\(x:A). if (x:A) = (a:A) then (b:int) else (int_of_num:num->int)0) =
    (if (a:A) IN (s:A->bool) then (b:int) else (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_DELTA);
|miz});;
let ISUM_DIFF = (Miz3_inline.theorem "@binding:Library/isum.ml:114:4:ISUM_DIFF:0" {miz|!(f:A->int) (s:A->bool) (t:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (t:A->bool) SUBSET (s:A->bool)
    ==> (isum:(A->bool)->(A->int)->int) ((s:A->bool) DIFF (t:A->bool))
        (f:A->int) =
        (int_sub:int->int->int)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((isum:(A->bool)->(A->int)->int) (t:A->bool) (f:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_DIFF);
|miz});;
let ISUM_DIFFS = (Miz3_inline.theorem "@binding:Library/isum.ml:115:4:ISUM_DIFFS:0" {miz|parameter f be num->int;
!(m:num) (n:num).
    (isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (\(k:num).
         (int_sub:int->int->int) ((f:num->int) (k:num))
         ((f:num->int) ((k:num) + 1))) =
    (if (m:num) <= (n:num)
     then (int_sub:int->int->int) ((f:num->int) (m:num))
          ((f:num->int) ((n:num) + 1))
     else (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_DIFFS);
|miz});;
let ISUM_EQ = (Miz3_inline.theorem "@binding:Library/isum.ml:116:4:ISUM_EQ:0" {miz|!(f:A->int) (g:A->int) (s:A->bool).
    (!(x:A).
         (x:A) IN (s:A->bool) ==> (f:A->int) (x:A) = (g:A->int) (x:A))
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int) =
        (isum:(A->bool)->(A->int)->int) (s:A->bool) (g:A->int) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_EQ);
|miz});;
let ISUM_EQ_0 = (Miz3_inline.theorem "@binding:Library/isum.ml:117:4:ISUM_EQ_0:0" {miz|!(f:A->int) (s:A->bool).
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (f:A->int) (x:A) = (int_of_num:num->int)0)
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int) =
        (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_EQ_0);
|miz});;
let ISUM_EQ_0_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:118:4:ISUM_EQ_0_NUMSEG:0" {miz|!(f:num->int) (m:num) (n:num).
    (!(i:num).
         (m:num) <= (i:num) /\ (i:num) <= (n:num)
         ==> (f:num->int) (i:num) = (int_of_num:num->int)0)
    ==> (isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int) =
        (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_EQ_0_NUMSEG);
|miz});;
let ISUM_EQ_GENERAL = (Miz3_inline.theorem "@binding:Library/isum.ml:119:4:ISUM_EQ_GENERAL:0" {miz|!(s:A->bool) (t:B->bool) (f:A->int) (g:B->int) (h:A->B).
    (!(y:B).
         (y:B) IN (t:B->bool)
         ==> (?!(x:A). (x:A) IN (s:A->bool) /\ (h:A->B) (x:A) = (y:B))) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (h:A->B) (x:A) IN (t:B->bool) /\
             (g:B->int) ((h:A->B) (x:A)) = (f:A->int) (x:A))
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int) =
        (isum:(B->bool)->(B->int)->int) (t:B->bool) (g:B->int) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_EQ_GENERAL);
|miz});;
let ISUM_EQ_GENERAL_INVERSES = (Miz3_inline.theorem "@binding:Library/isum.ml:120:4:ISUM_EQ_GENERAL_INVERSES:0" {miz|!(s:A->bool) (t:B->bool) (f:A->int) (g:B->int) (h:A->B) (k:B->A).
    (!(y:B).
         (y:B) IN (t:B->bool)
         ==> (k:B->A) (y:B) IN (s:A->bool) /\
             (h:A->B) ((k:B->A) (y:B)) = (y:B)) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (h:A->B) (x:A) IN (t:B->bool) /\
             (k:B->A) ((h:A->B) (x:A)) = (x:A) /\
             (g:B->int) ((h:A->B) (x:A)) = (f:A->int) (x:A))
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int) =
        (isum:(B->bool)->(B->int)->int) (t:B->bool) (g:B->int) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_EQ_GENERAL_INVERSES);
|miz});;
let ISUM_EQ_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:121:4:ISUM_EQ_NUMSEG:0" {miz|!(f:num->int) (g:num->int) (m:num) (n:num).
    (!(i:num).
         (m:num) <= (i:num) /\ (i:num) <= (n:num)
         ==> (f:num->int) (i:num) = (g:num->int) (i:num))
    ==> (isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int) =
        (isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (g:num->int) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_EQ_NUMSEG);
|miz});;
let ISUM_EQ_SUPERSET = (Miz3_inline.theorem "@binding:Library/isum.ml:122:4:ISUM_EQ_SUPERSET:0" {miz|parameter g be A->int;
!(f:A->int) (s:A->bool) (t:A->bool).
    (FINITE:(A->bool)->bool) (t:A->bool) /\
    (t:A->bool) SUBSET (s:A->bool) /\
    (!(x:A).
         (x:A) IN (t:A->bool) ==> (f:A->int) (x:A) = (g:A->int) (x:A)) /\
    (!(x:A).
         (x:A) IN (s:A->bool) /\ ~((x:A) IN (t:A->bool))
         ==> (f:A->int) (x:A) = (int_of_num:num->int)0)
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int) =
        (isum:(A->bool)->(A->int)->int) (t:A->bool) (g:A->int) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_EQ_SUPERSET);
|miz});;
let ISUM_GROUP = (Miz3_inline.theorem "@binding:Library/isum.ml:123:4:ISUM_GROUP:0" {miz|!(f:A->B) (g:A->int) (s:A->bool) (t:B->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) SUBSET
    (t:B->bool)
    ==> (isum:(B->bool)->(B->int)->int) (t:B->bool)
        (\(y:B).
             (isum:(A->bool)->(A->int)->int)
             {(x:A) | (x:A) IN (s:A->bool) /\ (f:A->B) (x:A) = (y:B)}
             (g:A->int)) =
        (isum:(A->bool)->(A->int)->int) (s:A->bool) (g:A->int) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_GROUP);
|miz});;
let ISUM_IMAGE = (Miz3_inline.theorem "@binding:Library/isum.ml:124:4:ISUM_IMAGE:0" {miz|!(f:A->B) (g:B->int) (s:A->bool).
    (!(x:A) (y:A).
         (x:A) IN (s:A->bool) /\
         (y:A) IN (s:A->bool) /\
         (f:A->B) (x:A) = (f:A->B) (y:A)
         ==> (x:A) = (y:A))
    ==> (isum:(B->bool)->(B->int)->int)
        ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
        (g:B->int) =
        (isum:(A->bool)->(A->int)->int) (s:A->bool)
        ((g:B->int) o (f:A->B)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_IMAGE);
|miz});;
let ISUM_IMAGE_GEN = (Miz3_inline.theorem "@binding:Library/isum.ml:125:4:ISUM_IMAGE_GEN:0" {miz|!(f:A->B) (g:A->int) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool) (g:A->int) =
        (isum:(B->bool)->(B->int)->int)
        ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
        (\(y:B).
             (isum:(A->bool)->(A->int)->int)
             {(x:A) | (x:A) IN (s:A->bool) /\ (f:A->B) (x:A) = (y:B)}
             (g:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_IMAGE_GEN);
|miz});;
let ISUM_IMAGE_LE = (Miz3_inline.theorem "@binding:Library/isum.ml:126:4:ISUM_IMAGE_LE:0" {miz|!(f:A->B) (g:B->int) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
             ((g:B->int) ((f:A->B) (x:A))))
    ==> (int_le:int->int->bool)
        ((isum:(B->bool)->(B->int)->int)
         ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
        (g:B->int))
        ((isum:(A->bool)->(A->int)->int) (s:A->bool)
        ((g:B->int) o (f:A->B))) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_IMAGE_LE);
|miz});;
let ISUM_IMAGE_NONZERO = (Miz3_inline.theorem "@binding:Library/isum.ml:127:4:ISUM_IMAGE_NONZERO:0" {miz|!(d:B->int) (i:A->B) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A) (y:A).
         (x:A) IN (s:A->bool) /\
         (y:A) IN (s:A->bool) /\
         ~((x:A) = (y:A)) /\
         (i:A->B) (x:A) = (i:A->B) (y:A)
         ==> (d:B->int) ((i:A->B) (x:A)) = (int_of_num:num->int)0)
    ==> (isum:(B->bool)->(B->int)->int)
        ((IMAGE:(A->B)->(A->bool)->B->bool) (i:A->B) (s:A->bool))
        (d:B->int) =
        (isum:(A->bool)->(A->int)->int) (s:A->bool)
        ((d:B->int) o (i:A->B)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_IMAGE_NONZERO);
|miz});;
let ISUM_INCL_EXCL = (Miz3_inline.theorem "@binding:Library/isum.ml:128:4:ISUM_INCL_EXCL:0" {miz|!(s:A->bool) (t:A->bool) (f:A->int).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (FINITE:(A->bool)->bool) (t:A->bool)
    ==> (int_add:int->int->int)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((isum:(A->bool)->(A->int)->int) (t:A->bool) (f:A->int)) =
        (int_add:int->int->int)
        ((isum:(A->bool)->(A->int)->int)
         ((s:A->bool) UNION (t:A->bool))
        (f:A->int))
        ((isum:(A->bool)->(A->int)->int)
         ((s:A->bool) INTER (t:A->bool))
        (f:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_INCL_EXCL);
|miz});;
let ISUM_INJECTION = (Miz3_inline.theorem "@binding:Library/isum.ml:129:4:ISUM_INJECTION:0" {miz|!(f:A->int) (p:A->A) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A). (x:A) IN (s:A->bool) ==> (p:A->A) (x:A) IN (s:A->bool)) /\
    (!(x:A) (y:A).
         (x:A) IN (s:A->bool) /\
         (y:A) IN (s:A->bool) /\
         (p:A->A) (x:A) = (p:A->A) (y:A)
         ==> (x:A) = (y:A))
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool)
        ((f:A->int) o (p:A->A)) =
        (isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_INJECTION);
|miz});;
let ISUM_LE = (Miz3_inline.theorem "@binding:Library/isum.ml:130:4:ISUM_LE:0" {miz|!(f:A->int) (g:A->int) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (int_le:int->int->bool) ((f:A->int) (x:A))
             ((g:A->int) (x:A)))
    ==> (int_le:int->int->bool)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (g:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_LE);
|miz});;
let ISUM_LE_INCLUDED = (Miz3_inline.theorem "@binding:Library/isum.ml:131:4:ISUM_LE_INCLUDED:0" {miz|!(f:A->int) (g:B->int) (s:A->bool) (t:B->bool) (i:B->A).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (FINITE:(B->bool)->bool) (t:B->bool) /\
    (!(y:B).
         (y:B) IN (t:B->bool)
         ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
             ((g:B->int) (y:B))) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (?(y:B).
                  (y:B) IN (t:B->bool) /\
                  (i:B->A) (y:B) = (x:A) /\
                  (int_le:int->int->bool) ((f:A->int) (x:A))
                  ((g:B->int) (y:B))))
    ==> (int_le:int->int->bool)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((isum:(B->bool)->(B->int)->int) (t:B->bool) (g:B->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_LE_INCLUDED);
|miz});;
let ISUM_LE_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:132:4:ISUM_LE_NUMSEG:0" {miz|!(f:num->int) (g:num->int) (m:num) (n:num).
    (!(i:num).
         (m:num) <= (i:num) /\ (i:num) <= (n:num)
         ==> (int_le:int->int->bool) ((f:num->int) (i:num))
             ((g:num->int) (i:num)))
    ==> (int_le:int->int->bool)
        ((isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int))
        ((isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (g:num->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_LE_NUMSEG);
|miz});;
let ISUM_LMUL = (Miz3_inline.theorem "@binding:Library/isum.ml:133:4:ISUM_LMUL:0" {miz|!(f:A->int) (c:int) (s:A->bool).
    (isum:(A->bool)->(A->int)->int) (s:A->bool)
    (\(x:A). (int_mul:int->int->int) (c:int) ((f:A->int) (x:A))) =
    (int_mul:int->int->int) (c:int)
    ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_LMUL);
|miz});;
let ISUM_LT = (Miz3_inline.theorem "@binding:Library/isum.ml:134:4:ISUM_LT:0" {miz|!(f:A->int) (g:A->int) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (int_le:int->int->bool) ((f:A->int) (x:A))
             ((g:A->int) (x:A))) /\
    (?(x:A).
         (x:A) IN (s:A->bool) /\
         (int_lt:int->int->bool) ((f:A->int) (x:A)) ((g:A->int) (x:A)))
    ==> (int_lt:int->int->bool)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (g:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_LT);
|miz});;
let ISUM_LT_ALL = (Miz3_inline.theorem "@binding:Library/isum.ml:135:4:ISUM_LT_ALL:0" {miz|!(f:A->int) (g:A->int) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    ~((s:A->bool) = {}) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (int_lt:int->int->bool) ((f:A->int) (x:A))
             ((g:A->int) (x:A)))
    ==> (int_lt:int->int->bool)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (g:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_LT_ALL);
|miz});;
let ISUM_MULTICOUNT = (Miz3_inline.theorem "@binding:Library/isum.ml:136:4:ISUM_MULTICOUNT:0" {miz|!(R:A->B->bool) (s:A->bool) (t:B->bool) (k:num).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (FINITE:(B->bool)->bool) (t:B->bool) /\
    (!(j:B).
         (j:B) IN (t:B->bool)
         ==> (CARD:(A->bool)->num)
             {(i:A) | (i:A) IN (s:A->bool) /\
                      (R:A->B->bool) (i:A) (j:B)} =
             (k:num))
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool)
        (\(i:A).
             (int_of_num:num->int)((CARD:(B->bool)->num)
                                  {(j:B) | (j:B) IN (t:B->bool) /\
                                           (R:A->B->bool) (i:A) (j:B)})) =
        (int_of_num:num->int)((k:num) *
                              (CARD:(B->bool)->num) (t:B->bool)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_MULTICOUNT);
|miz});;
let ISUM_MULTICOUNT_GEN = (Miz3_inline.theorem "@binding:Library/isum.ml:137:4:ISUM_MULTICOUNT_GEN:0" {miz|!(R:A->B->bool) (s:A->bool) (t:B->bool) (k:B->num).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (FINITE:(B->bool)->bool) (t:B->bool) /\
    (!(j:B).
         (j:B) IN (t:B->bool)
         ==> (CARD:(A->bool)->num)
             {(i:A) | (i:A) IN (s:A->bool) /\
                      (R:A->B->bool) (i:A) (j:B)} =
             (k:B->num) (j:B))
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool)
        (\(i:A).
             (int_of_num:num->int)((CARD:(B->bool)->num)
                                  {(j:B) | (j:B) IN (t:B->bool) /\
                                           (R:A->B->bool) (i:A) (j:B)})) =
        (isum:(B->bool)->(B->int)->int) (t:B->bool)
        (\(i:B). (int_of_num:num->int)((k:B->num) (i:B))) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_MULTICOUNT_GEN);
|miz});;
let ISUM_NEG = (Miz3_inline.theorem "@binding:Library/isum.ml:138:4:ISUM_NEG:0" {miz|!(f:A->int) (s:A->bool).
    (isum:(A->bool)->(A->int)->int) (s:A->bool)
    (\(x:A). (int_neg:int->int) ((f:A->int) (x:A))) =
    (int_neg:int->int)
    ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_NEG);
|miz});;
let ISUM_OFFSET = (Miz3_inline.theorem "@binding:Library/isum.ml:139:4:ISUM_OFFSET:0" {miz|!(p:num) (f:num->int) (m:num) (n:num).
    (isum:(num->bool)->(num->int)->int)
    ((m:num) + (p:num)..(n:num) + (p:num))
    (f:num->int) =
    (isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (\(i:num). (f:num->int) ((i:num) + (p:num))) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_OFFSET);
|miz});;
let ISUM_OFFSET_0 = (Miz3_inline.theorem "@binding:Library/isum.ml:140:4:ISUM_OFFSET_0:0" {miz|!(f:num->int) (m:num) (n:num).
    (m:num) <= (n:num)
    ==> (isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int) =
        (isum:(num->bool)->(num->int)->int) (0..(n:num) - (m:num))
        (\(i:num). (f:num->int) ((i:num) + (m:num))) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_OFFSET_0);
|miz});;
let ISUM_PARTIAL_PRE = (Miz3_inline.theorem "@binding:Library/isum.ml:141:4:ISUM_PARTIAL_PRE:0" {miz|!(f:num->int) (g:num->int) (m:num) (n:num).
    (isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (\(k:num).
         (int_mul:int->int->int) ((f:num->int) (k:num))
         ((int_sub:int->int->int) ((g:num->int) (k:num))
         ((g:num->int) ((k:num) - 1)))) =
    (if (m:num) <= (n:num)
     then (int_sub:int->int->int)
          ((int_sub:int->int->int)
           ((int_mul:int->int->int) ((f:num->int) ((n:num) + 1))
           ((g:num->int) (n:num)))
          ((int_mul:int->int->int) ((f:num->int) (m:num))
          ((g:num->int) ((m:num) - 1))))
          ((isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
          (\(k:num).
               (int_mul:int->int->int) ((g:num->int) (k:num))
               ((int_sub:int->int->int) ((f:num->int) ((k:num) + 1))
               ((f:num->int) (k:num)))))
     else (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_PARTIAL_PRE);
|miz});;
let ISUM_PARTIAL_SUC = (Miz3_inline.theorem "@binding:Library/isum.ml:142:4:ISUM_PARTIAL_SUC:0" {miz|!(f:num->int) (g:num->int) (m:num) (n:num).
    (isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (\(k:num).
         (int_mul:int->int->int) ((f:num->int) (k:num))
         ((int_sub:int->int->int) ((g:num->int) ((k:num) + 1))
         ((g:num->int) (k:num)))) =
    (if (m:num) <= (n:num)
     then (int_sub:int->int->int)
          ((int_sub:int->int->int)
           ((int_mul:int->int->int) ((f:num->int) ((n:num) + 1))
           ((g:num->int) ((n:num) + 1)))
          ((int_mul:int->int->int) ((f:num->int) (m:num))
          ((g:num->int) (m:num))))
          ((isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
          (\(k:num).
               (int_mul:int->int->int) ((g:num->int) ((k:num) + 1))
               ((int_sub:int->int->int) ((f:num->int) ((k:num) + 1))
               ((f:num->int) (k:num)))))
     else (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_PARTIAL_SUC);
|miz});;
let ISUM_POS_BOUND = (Miz3_inline.theorem "@binding:Library/isum.ml:143:4:ISUM_POS_BOUND:0" {miz|!(f:A->int) (b:int) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
             ((f:A->int) (x:A))) /\
    (int_le:int->int->bool)
    ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
    (b:int)
    ==> (!(x:A).
             (x:A) IN (s:A->bool)
             ==> (int_le:int->int->bool) ((f:A->int) (x:A)) (b:int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_POS_BOUND);
|miz});;
let ISUM_POS_EQ_0 = (Miz3_inline.theorem "@binding:Library/isum.ml:144:4:ISUM_POS_EQ_0:0" {miz|!(f:A->int) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
             ((f:A->int) (x:A))) /\
    (isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int) =
    (int_of_num:num->int)0
    ==> (!(x:A).
             (x:A) IN (s:A->bool)
             ==> (f:A->int) (x:A) = (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_POS_EQ_0);
|miz});;
let ISUM_POS_EQ_0_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:145:4:ISUM_POS_EQ_0_NUMSEG:0" {miz|!(f:num->int) (m:num) (n:num).
    (!(p:num).
         (m:num) <= (p:num) /\ (p:num) <= (n:num)
         ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
             ((f:num->int) (p:num))) /\
    (isum:(num->bool)->(num->int)->int) ((m:num)..(n:num)) (f:num->int) =
    (int_of_num:num->int)0
    ==> (!(p:num).
             (m:num) <= (p:num) /\ (p:num) <= (n:num)
             ==> (f:num->int) (p:num) = (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_POS_EQ_0_NUMSEG);
|miz});;
let ISUM_POS_LE = (Miz3_inline.theorem "@binding:Library/isum.ml:146:4:ISUM_POS_LE:0" {miz|parameter f be A->int;
!(s:A->bool).
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
             ((f:A->int) (x:A)))
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_POS_LE);
|miz});;
let ISUM_POS_LE_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:147:4:ISUM_POS_LE_NUMSEG:0" {miz|!(m:num) (n:num) (f:num->int).
    (!(p:num).
         (m:num) <= (p:num) /\ (p:num) <= (n:num)
         ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
             ((f:num->int) (p:num)))
    ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_POS_LE_NUMSEG);
|miz});;
let ISUM_RESTRICT = (Miz3_inline.theorem "@binding:Library/isum.ml:148:4:ISUM_RESTRICT:0" {miz|!(f:A->int) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool)
        (\(x:A).
             if (x:A) IN (s:A->bool)
             then (f:A->int) (x:A)
             else (int_of_num:num->int)0) =
        (isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_RESTRICT);
|miz});;
let ISUM_RESTRICT_SET = (Miz3_inline.theorem "@binding:Library/isum.ml:149:4:ISUM_RESTRICT_SET:0" {miz|!(P:A->bool) (s:A->bool) (f:A->int).
    (isum:(A->bool)->(A->int)->int)
    {(x:A) | (x:A) IN (s:A->bool) /\ (P:A->bool) (x:A)}
    (f:A->int) =
    (isum:(A->bool)->(A->int)->int) (s:A->bool)
    (\(x:A).
         if (P:A->bool) (x:A)
         then (f:A->int) (x:A)
         else (int_of_num:num->int)0) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_RESTRICT_SET);
|miz});;
let ISUM_RMUL = (Miz3_inline.theorem "@binding:Library/isum.ml:150:4:ISUM_RMUL:0" {miz|!(f:A->int) (c:int) (s:A->bool).
    (isum:(A->bool)->(A->int)->int) (s:A->bool)
    (\(x:A). (int_mul:int->int->int) ((f:A->int) (x:A)) (c:int)) =
    (int_mul:int->int->int)
    ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
    (c:int) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_RMUL);
|miz});;
let ISUM_SING = (Miz3_inline.theorem "@binding:Library/isum.ml:151:4:ISUM_SING:0" {miz|!(f:A->int) (x:A).
    (isum:(A->bool)->(A->int)->int) {(x:A)} (f:A->int) =
    (f:A->int) (x:A) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SING);
|miz});;
let ISUM_SING_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:152:4:ISUM_SING_NUMSEG:0" {miz|!(f:num->int) (n:num).
    (isum:(num->bool)->(num->int)->int) ((n:num)..(n:num)) (f:num->int) =
    (f:num->int) (n:num) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SING_NUMSEG);
|miz});;
let ISUM_SUB = (Miz3_inline.theorem "@binding:Library/isum.ml:153:4:ISUM_SUB:0" {miz|!(f:A->int) (g:A->int) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool)
        (\(x:A).
             (int_sub:int->int->int) ((f:A->int) (x:A))
             ((g:A->int) (x:A))) =
        (int_sub:int->int->int)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (g:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SUB);
|miz});;
let ISUM_SUBSET = (Miz3_inline.theorem "@binding:Library/isum.ml:154:4:ISUM_SUBSET:0" {miz|!(u:A->bool) (v:A->bool) (f:A->int).
    (FINITE:(A->bool)->bool) (u:A->bool) /\
    (FINITE:(A->bool)->bool) (v:A->bool) /\
    (!(x:A).
         (x:A) IN (u:A->bool) DIFF (v:A->bool)
         ==> (int_le:int->int->bool) ((f:A->int) (x:A))
             ((int_of_num:num->int)0)) /\
    (!(x:A).
         (x:A) IN (v:A->bool) DIFF (u:A->bool)
         ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
             ((f:A->int) (x:A)))
    ==> (int_le:int->int->bool)
        ((isum:(A->bool)->(A->int)->int) (u:A->bool) (f:A->int))
        ((isum:(A->bool)->(A->int)->int) (v:A->bool) (f:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SUBSET);
|miz});;
let ISUM_SUBSET_SIMPLE = (Miz3_inline.theorem "@binding:Library/isum.ml:155:4:ISUM_SUBSET_SIMPLE:0" {miz|!(u:A->bool) (v:A->bool) (f:A->int).
    (FINITE:(A->bool)->bool) (v:A->bool) /\
    (u:A->bool) SUBSET (v:A->bool) /\
    (!(x:A).
         (x:A) IN (v:A->bool) DIFF (u:A->bool)
         ==> (int_le:int->int->bool) ((int_of_num:num->int)0)
             ((f:A->int) (x:A)))
    ==> (int_le:int->int->bool)
        ((isum:(A->bool)->(A->int)->int) (u:A->bool) (f:A->int))
        ((isum:(A->bool)->(A->int)->int) (v:A->bool) (f:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SUBSET_SIMPLE);
|miz});;
let ISUM_SUB_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:156:4:ISUM_SUB_NUMSEG:0" {miz|!(f:num->int) (g:num->int) (m:num) (n:num).
    (isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (\(i:num).
         (int_sub:int->int->int) ((f:num->int) (i:num))
         ((g:num->int) (i:num))) =
    (int_sub:int->int->int)
    ((isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (f:num->int))
    ((isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (g:num->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SUB_NUMSEG);
|miz});;
let ISUM_ISUM_RESTRICT = (Miz3_inline.theorem "@binding:Library/isum.ml:157:4:ISUM_ISUM_RESTRICT:0" {miz|!(R:A->B->bool) (f:A->B->int) (s:A->bool) (t:B->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (FINITE:(B->bool)->bool) (t:B->bool)
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool)
        (\(x:A).
             (isum:(B->bool)->(B->int)->int)
             {(y:B) | (y:B) IN (t:B->bool) /\
                      (R:A->B->bool) (x:A) (y:B)}
             ((f:A->B->int) (x:A))) =
        (isum:(B->bool)->(B->int)->int) (t:B->bool)
        (\(y:B).
             (isum:(A->bool)->(A->int)->int)
             {(x:A) | (x:A) IN (s:A->bool) /\
                      (R:A->B->bool) (x:A) (y:B)}
             (\(x:A). (f:A->B->int) (x:A) (y:B))) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SUM_RESTRICT);
|miz});;
let ISUM_SUPERSET = (Miz3_inline.theorem "@binding:Library/isum.ml:158:4:ISUM_SUPERSET:0" {miz|!(f:A->int) (u:A->bool) (v:A->bool).
    (u:A->bool) SUBSET (v:A->bool) /\
    (!(x:A).
         (x:A) IN (v:A->bool) /\ ~((x:A) IN (u:A->bool))
         ==> (f:A->int) (x:A) = (int_of_num:num->int)0)
    ==> (isum:(A->bool)->(A->int)->int) (v:A->bool) (f:A->int) =
        (isum:(A->bool)->(A->int)->int) (u:A->bool) (f:A->int) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SUPERSET);
|miz});;
let ISUM_SWAP = (Miz3_inline.theorem "@binding:Library/isum.ml:159:4:ISUM_SWAP:0" {miz|!(f:A->B->int) (s:A->bool) (t:B->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (FINITE:(B->bool)->bool) (t:B->bool)
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool)
        (\(i:A).
             (isum:(B->bool)->(B->int)->int) (t:B->bool)
             ((f:A->B->int) (i:A))) =
        (isum:(B->bool)->(B->int)->int) (t:B->bool)
        (\(j:B).
             (isum:(A->bool)->(A->int)->int) (s:A->bool)
             (\(i:A). (f:A->B->int) (i:A) (j:B))) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SWAP);
|miz});;
let ISUM_SWAP_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:160:4:ISUM_SWAP_NUMSEG:0" {miz|!(a:num) (b:num) (c:num) (d:num) (f:num->num->int).
    (isum:(num->bool)->(num->int)->int) ((a:num)..(b:num))
    (\(i:num).
         (isum:(num->bool)->(num->int)->int) ((c:num)..(d:num))
         ((f:num->num->int) (i:num))) =
    (isum:(num->bool)->(num->int)->int) ((c:num)..(d:num))
    (\(j:num).
         (isum:(num->bool)->(num->int)->int) ((a:num)..(b:num))
         (\(i:num). (f:num->num->int) (i:num) (j:num))) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SWAP_NUMSEG);
|miz});;
let ISUM_TRIV_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:161:4:ISUM_TRIV_NUMSEG:0" {miz|!(f:num->int) (m:num) (n:num).
    (n:num) < (m:num)
    ==> (isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
        (f:num->int) =
        (int_of_num:num->int)0 [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_TRIV_NUMSEG);
|miz});;
let ISUM_UNION = (Miz3_inline.theorem "@binding:Library/isum.ml:162:4:ISUM_UNION:0" {miz|!(f:A->int) (s:A->bool) (t:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (FINITE:(A->bool)->bool) (t:A->bool) /\
    (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool) (t:A->bool)
    ==> (isum:(A->bool)->(A->int)->int) ((s:A->bool) UNION (t:A->bool))
        (f:A->int) =
        (int_add:int->int->int)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((isum:(A->bool)->(A->int)->int) (t:A->bool) (f:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_UNION);
|miz});;
let ISUM_UNIONS_NONZERO = (Miz3_inline.theorem "@binding:Library/isum.ml:163:4:ISUM_UNIONS_NONZERO:0" {miz|!(f:A->int) (s:(A->bool)->bool).
    (FINITE:((A->bool)->bool)->bool) (s:(A->bool)->bool) /\
    (!(t:A->bool).
         (t:A->bool) IN (s:(A->bool)->bool)
         ==> (FINITE:(A->bool)->bool) (t:A->bool)) /\
    (!(t1:A->bool) (t2:A->bool) (x:A).
         (t1:A->bool) IN (s:(A->bool)->bool) /\
         (t2:A->bool) IN (s:(A->bool)->bool) /\
         ~((t1:A->bool) = (t2:A->bool)) /\
         (x:A) IN (t1:A->bool) /\
         (x:A) IN (t2:A->bool)
         ==> (f:A->int) (x:A) = (int_of_num:num->int)0)
    ==> (isum:(A->bool)->(A->int)->int)
        ((UNIONS:((A->bool)->bool)->A->bool) (s:(A->bool)->bool))
        (f:A->int) =
        (isum:((A->bool)->bool)->((A->bool)->int)->int)
        (s:(A->bool)->bool)
        (\(t:A->bool).
             (isum:(A->bool)->(A->int)->int) (t:A->bool) (f:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_UNIONS_NONZERO);
|miz});;
let ISUM_UNION_EQ = (Miz3_inline.theorem "@binding:Library/isum.ml:164:4:ISUM_UNION_EQ:0" {miz|parameter f be A->int;
!(s:A->bool) (t:A->bool) (u:A->bool).
    (FINITE:(A->bool)->bool) (u:A->bool) /\
    (s:A->bool) INTER (t:A->bool) = {} /\
    (s:A->bool) UNION (t:A->bool) = (u:A->bool)
    ==> (int_add:int->int->int)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((isum:(A->bool)->(A->int)->int) (t:A->bool) (f:A->int)) =
        (isum:(A->bool)->(A->int)->int) (u:A->bool) (f:A->int) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_UNION_EQ);
|miz});;
let ISUM_UNION_LZERO = (Miz3_inline.theorem "@binding:Library/isum.ml:165:4:ISUM_UNION_LZERO:0" {miz|!(f:A->int) (u:A->bool) (v:A->bool).
    (FINITE:(A->bool)->bool) (v:A->bool) /\
    (!(x:A).
         (x:A) IN (u:A->bool) /\ ~((x:A) IN (v:A->bool))
         ==> (f:A->int) (x:A) = (int_of_num:num->int)0)
    ==> (isum:(A->bool)->(A->int)->int) ((u:A->bool) UNION (v:A->bool))
        (f:A->int) =
        (isum:(A->bool)->(A->int)->int) (v:A->bool) (f:A->int) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_UNION_LZERO);
|miz});;
let ISUM_UNION_NONZERO = (Miz3_inline.theorem "@binding:Library/isum.ml:166:4:ISUM_UNION_NONZERO:0" {miz|!(f:A->int) (s:A->bool) (t:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (FINITE:(A->bool)->bool) (t:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool) INTER (t:A->bool)
         ==> (f:A->int) (x:A) = (int_of_num:num->int)0)
    ==> (isum:(A->bool)->(A->int)->int) ((s:A->bool) UNION (t:A->bool))
        (f:A->int) =
        (int_add:int->int->int)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((isum:(A->bool)->(A->int)->int) (t:A->bool) (f:A->int)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_UNION_NONZERO);
|miz});;
let ISUM_UNION_RZERO = (Miz3_inline.theorem "@binding:Library/isum.ml:167:4:ISUM_UNION_RZERO:0" {miz|!(f:A->int) (u:A->bool) (v:A->bool).
    (FINITE:(A->bool)->bool) (u:A->bool) /\
    (!(x:A).
         (x:A) IN (v:A->bool) /\ ~((x:A) IN (u:A->bool))
         ==> (f:A->int) (x:A) = (int_of_num:num->int)0)
    ==> (isum:(A->bool)->(A->int)->int) ((u:A->bool) UNION (v:A->bool))
        (f:A->int) =
        (isum:(A->bool)->(A->int)->int) (u:A->bool) (f:A->int) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_UNION_RZERO);
|miz});;
let ISUM_ZERO_EXISTS = (Miz3_inline.theorem "@binding:Library/isum.ml:168:4:ISUM_ZERO_EXISTS:0" {miz|!(u:A->int) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (isum:(A->bool)->(A->int)->int) (s:A->bool) (u:A->int) =
    (int_of_num:num->int)0
    ==> (!(i:A).
             (i:A) IN (s:A->bool)
             ==> (u:A->int) (i:A) = (int_of_num:num->int)0) \/
        (?(j:A) (k:A).
             (j:A) IN (s:A->bool) /\
             (int_lt:int->int->bool) ((u:A->int) (j:A))
             ((int_of_num:num->int)0) /\
             (k:A) IN (s:A->bool) /\
             (int_gt:int->int->bool) ((u:A->int) (k:A))
             ((int_of_num:num->int)0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_ZERO_EXISTS);
|miz});;
let REAL_OF_NUM_ISUM = (Miz3_inline.theorem "@binding:Library/isum.ml:169:4:REAL_OF_NUM_ISUM:0" {miz|!(f:A->num) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (int_of_num:num->int)((nsum:(A->bool)->(A->num)->num)
                              (s:A->bool)
                             (f:A->num)) =
        (isum:(A->bool)->(A->int)->int) (s:A->bool)
        (\(x:A). (int_of_num:num->int)((f:A->num) (x:A))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_SUM);
|miz});;
let REAL_OF_NUM_ISUM_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:170:4:REAL_OF_NUM_ISUM_NUMSEG:0" {miz|!(f:num->num) (m:num) (n:num).
    (int_of_num:num->int)((nsum:(num->bool)->(num->num)->num)
                          ((m:num)..(n:num))
                         (f:num->num)) =
    (isum:(num->bool)->(num->int)->int) ((m:num)..(n:num))
    (\(i:num). (int_of_num:num->int)((f:num->num) (i:num))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_SUM_NUMSEG);
|miz});;

(* ------------------------------------------------------------------------- *)
(* Manually derive the few cases where it doesn't.                           *)
(*                                                                           *)
(* Note that SUM_BOUND_GEN and SUM_BOUND_LT_GEN don't seem to have immediate *)
(* analogs over the integers since they involve division.                    *)
(*                                                                           *)
(* Should really roll ADMISSIBLE_ISUM into "define" as well.                 *)
(* ------------------------------------------------------------------------- *)

let ISUM_ISUM_PRODUCT = Miz3_inline.prove
 (`!s:A->bool t:A->B->bool x.
        FINITE s /\ (!i. i IN s ==> FINITE(t i))
        ==> isum s (\i. isum (t i) (x i)) =
            isum {i,j | i IN s /\ j IN t i} (\(i,j). x i j)`,
  ("@binding:Library/isum.ml:181:4:ISUM_ISUM_PRODUCT:0", {miz|!(s:A->bool) (t:A->B->bool) (x:A->B->int).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(i:A).
         (i:A) IN (s:A->bool)
         ==> (FINITE:(B->bool)->bool) ((t:A->B->bool) (i:A)))
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool)
        (\(i:A).
             (isum:(B->bool)->(B->int)->int) ((t:A->B->bool) (i:A))
             ((x:A->B->int) (i:A))) =
        (isum:(A#B->bool)->(A#B->int)->int)
        {(i:A),(j:B) | (i:A) IN (s:A->bool) /\
                       (j:B) IN (t:A->B->bool) (i:A)}
        (\((i:A),(j:B)). (x:A->B->int) (i:A) (j:B)) [1]
proof
  (monoidal:(int->int->int)->bool) (int_add:int->int->int) [2]
    by REWRITE_TAC [MONOIDAL_INT_ADD];
  !(s:A->bool) (t:A->B->bool) (x:A->B->int).
      (FINITE:(A->bool)->bool) (s:A->bool) /\
      (!(i:A).
           (i:A) IN (s:A->bool)
           ==> (FINITE:(B->bool)->bool) ((t:A->B->bool) (i:A)))
      ==> (iterate:(int->int->int)->(A->bool)->(A->int)->int)
          (int_add:int->int->int)
          (s:A->bool)
          (\(i:A).
               (iterate:(int->int->int)->(B->bool)->(B->int)->int)
               (int_add:int->int->int)
               ((t:A->B->bool) (i:A))
               ((x:A->B->int) (i:A))) =
          (iterate:(int->int->int)->(A#B->bool)->(A#B->int)->int)
          (int_add:int->int->int)
          {(i:A),(j:B) | (i:A) IN (s:A->bool) /\
                         (j:B) IN (t:A->B->bool) (i:A)}
          (\((i:A),(j:B)). (x:A->B->int) (i:A) (j:B)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ITERATE_ITERATE_PRODUCT),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [isum]),3;
|miz}));;

let ADMISSIBLE_ISUM = Miz3_inline.prove
 (`!(<<) p:(B->C)->P->bool s:P->A h a b.
        admissible(<<) (\f (k,x). a(x) <= k /\ k <= b(x) /\ p f x)
                       (\(k,x). s x) (\f (k,x). h f x k)
   ==> admissible(<<) p s (\f x. isum(a(x)..b(x)) (h f x))`,
  ("@binding:Library/isum.ml:189:4:ADMISSIBLE_ISUM:0", {miz|!(v:B->A->bool) (p:(B->C)->P->bool) (s:P->A) (h:(B->C)->P->num->int) 
    (a:P->num) (b:P->num).
    (admissible:(B->A->bool)->((B->C)->num#P->bool)->(num#P->A)->((B->C)->num#P->int)->bool)
    (v:B->A->bool)
    (\(f:B->C) ((k:num),(x:P)).
         (a:P->num) (x:P) <= (k:num) /\
         (k:num) <= (b:P->num) (x:P) /\
         (p:(B->C)->P->bool) (f:B->C) (x:P))
    (\((k:num),(x:P)). (s:P->A) (x:P))
    (\(f:B->C) ((k:num),(x:P)).
         (h:(B->C)->P->num->int) (f:B->C) (x:P) (k:num))
    ==> (admissible:(B->A->bool)->((B->C)->P->bool)->(P->A)->((B->C)->P->int)->bool)
        (v:B->A->bool)
        (p:(B->C)->P->bool)
        (s:P->A)
        (\(f:B->C) (x:P).
             (isum:(num->bool)->(num->int)->int)
             ((a:P->num) (x:P)..(b:P->num) (x:P))
             ((h:(B->C)->P->num->int) (f:B->C) (x:P))) [1]
proof
  !(p:(B->C)->P->bool) (v:B->A->bool) (s:P->A) (f:B->C) 
      (g:B->C) (a:P->num) (b:P->num) (h:(B->C)->P->num->int) 
      (a':P).
      (!(z:B).
           (v:B->A->bool) (z:B) ((s:P->A) (a':P))
           ==> (f:B->C) (z:B) = (g:B->C) (z:B))
      ==> (p:(B->C)->P->bool) (g:B->C) (a':P)
      ==> (p:(B->C)->P->bool) (f:B->C) (a':P)
      ==> (!(f:B->C) (g:B->C) (p1:num) (p2:P).
               ((a:P->num) (p2:P) <= (p1:num) /\
                (p1:num) <= (b:P->num) (p2:P) /\
                (p:(B->C)->P->bool) (f:B->C) (p2:P)) /\
               ((a:P->num) (p2:P) <= (p1:num) /\
                (p1:num) <= (b:P->num) (p2:P) /\
                (p:(B->C)->P->bool) (g:B->C) (p2:P)) /\
               (!(z:B).
                    (v:B->A->bool) (z:B) ((s:P->A) (p2:P))
                    ==> (f:B->C) (z:B) = (g:B->C) (z:B))
               ==> (h:(B->C)->P->num->int) (f:B->C) (p2:P) (p1:num) =
                   (h:(B->C)->P->num->int) (g:B->C) (p2:P) (p1:num))
      ==> (isum:(num->bool)->(num->int)->int)
          ((a:P->num) (a':P)..(b:P->num) (a':P))
          ((h:(B->C)->P->num->int) (f:B->C) (a':P)) =
          (isum:(num->bool)->(num->int)->int)
          ((a:P->num) (a':P)..(b:P->num) (a':P))
          ((h:(B->C)->P->num->int) (g:B->C) (a':P)) [2]
  proof
    let p be (B->C)->P->bool;
    let << be B->A->bool;
    let s be P->A;
    let f g be B->C;
    let a b be P->num;
    let h be (B->C)->P->num->int;
    let a' be P;
    assume !(z:B).
               (z:B) << (s:P->A) (a':P)
               ==> (f:B->C) (z:B) = (g:B->C) (z:B) [3];
    assume (p:(B->C)->P->bool) (g:B->C) (a':P) [4];
    assume (p:(B->C)->P->bool) (f:B->C) (a':P) [5];
    assume !(f:B->C) (g:B->C) (p1:num) (p2:P).
               ((a:P->num) (p2:P) <= (p1:num) /\
                (p1:num) <= (b:P->num) (p2:P) /\
                (p:(B->C)->P->bool) (f:B->C) (p2:P)) /\
               ((a:P->num) (p2:P) <= (p1:num) /\
                (p1:num) <= (b:P->num) (p2:P) /\
                (p:(B->C)->P->bool) (g:B->C) (p2:P)) /\
               (!(z:B).
                    (z:B) << (s:P->A) (p2:P)
                    ==> (f:B->C) (z:B) = (g:B->C) (z:B))
               ==> (h:(B->C)->P->num->int) (f:B->C) (p2:P) (p1:num) =
                   (h:(B->C)->P->num->int) (g:B->C) (p2:P) (p1:num) [6];
    !(i:num).
        (a:P->num) (a':P) <= (i:num) /\ (i:num) <= (b:P->num) (a':P)
        ==> (h:(B->C)->P->num->int) (f:B->C) (a':P) (i:num) =
            (h:(B->C)->P->num->int) (g:B->C) (a':P) (i:num) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC ISUM_EQ_NUMSEG),6,5,4,3,7;
  !(v:B->A->bool) (p:(B->C)->P->bool) (s:P->A) (h:(B->C)->P->num->int) 
      (a:P->num) (b:P->num).
      (!(f:B->C) (g:B->C) (p1:num) (p2:P).
           ((a:P->num) (p2:P) <= (p1:num) /\
            (p1:num) <= (b:P->num) (p2:P) /\
            (p:(B->C)->P->bool) (f:B->C) (p2:P)) /\
           ((a:P->num) (p2:P) <= (p1:num) /\
            (p1:num) <= (b:P->num) (p2:P) /\
            (p:(B->C)->P->bool) (g:B->C) (p2:P)) /\
           (!(z:B).
                (v:B->A->bool) (z:B) ((s:P->A) (p2:P))
                ==> (f:B->C) (z:B) = (g:B->C) (z:B))
           ==> (h:(B->C)->P->num->int) (f:B->C) (p2:P) (p1:num) =
               (h:(B->C)->P->num->int) (g:B->C) (p2:P) (p1:num))
      ==> (!(f:B->C) (g:B->C) (a':P).
               (p:(B->C)->P->bool) (f:B->C) (a':P) /\
               (p:(B->C)->P->bool) (g:B->C) (a':P) /\
               (!(z:B).
                    (v:B->A->bool) (z:B) ((s:P->A) (a':P))
                    ==> (f:B->C) (z:B) = (g:B->C) (z:B))
               ==> (isum:(num->bool)->(num->int)->int)
                   ((a:P->num) (a':P)..(b:P->num) (a':P))
                   ((h:(B->C)->P->num->int) (f:B->C) (a':P)) =
                   (isum:(num->bool)->(num->int)->int)
                   ((a:P->num) (a':P)..(b:P->num) (a':P))
                   ((h:(B->C)->P->num->int) (g:B->C) (a':P))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [admissible; FORALL_PAIR_THM]),8;
|miz}));;

let INT_SUB_POW_L1 = Miz3_inline.prove
 (`!x n. 1 <= n ==> &1 - x pow n = (&1 - x) * isum (0..n - 1) (\i. x pow i)`,
  ("@binding:Library/isum.ml:197:4:INT_SUB_POW_L1:0", {miz|!(x:int) (n:num).
    1 <= (n:num)
    ==> (int_sub:int->int->int) ((int_of_num:num->int)1)
        ((int_pow:int->num->int) (x:int) (n:num)) =
        (int_mul:int->int->int)
        ((int_sub:int->int->int) ((int_of_num:num->int)1) (x:int))
        ((isum:(num->bool)->(num->int)->int) (0..(n:num) - 1)
        (\(i:num). (int_pow:int->num->int) (x:int) (i:num))) [1] by SIMP_TAC [INT_OF_REAL_THM REAL_SUB_POW_L1; ETA_AX];
|miz}));;

let INT_SUB_POW_R1 = Miz3_inline.prove
 (`!x n. 1 <= n ==> x pow n - &1 = (x - &1) * isum (0..n - 1) (\i. x pow i)`,
  ("@binding:Library/isum.ml:201:4:INT_SUB_POW_R1:0", {miz|!(x:int) (n:num).
    1 <= (n:num)
    ==> (int_sub:int->int->int)
        ((int_pow:int->num->int) (x:int) (n:num))
        ((int_of_num:num->int)1) =
        (int_mul:int->int->int)
        ((int_sub:int->int->int) (x:int) ((int_of_num:num->int)1))
        ((isum:(num->bool)->(num->int)->int) (0..(n:num) - 1)
        (\(i:num). (int_pow:int->num->int) (x:int) (i:num))) [1] by SIMP_TAC [INT_OF_REAL_THM REAL_SUB_POW_R1; ETA_AX];
|miz}));;

let ISUM_UNIV = Miz3_inline.prove
 (`!f:A->int s. support (+) f (:A) SUBSET s ==> isum s f = isum (:A) f`,
  ("@binding:Library/isum.ml:205:4:ISUM_UNIV:0", {miz|!(f:A->int) (s:A->bool).
    (support:(int->int->int)->(A->int)->(A->bool)->A->bool)
    (int_add:int->int->int)
    (f:A->int)
    (:A) SUBSET
    (s:A->bool)
    ==> (isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int) =
        (isum:(A->bool)->(A->int)->int) (:A) (f:A->int) [1]
proof
  (monoidal:(int->int->int)->bool) (int_add:int->int->int) [2]
    by REWRITE_TAC [MONOIDAL_INT_ADD];
  !(f:A->int) (s:A->bool).
      (support:(int->int->int)->(A->int)->(A->bool)->A->bool)
      (int_add:int->int->int)
      (f:A->int)
      (:A) SUBSET
      (s:A->bool)
      ==> (iterate:(int->int->int)->(A->bool)->(A->int)->int)
          (int_add:int->int->int)
          (s:A->bool)
          (f:A->int) =
          (iterate:(int->int->int)->(A->bool)->(A->int)->int)
          (int_add:int->int->int)
          (:A)
          (f:A->int) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ITERATE_UNIV),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [isum]),3;
|miz}));;

let ISUM_CLOSED = Miz3_inline.prove
 (`!P f:A->int s.
        P(&0) /\ (!x y. P x /\ P y ==> P(x + y)) /\ (!a. a IN s ==> P(f a))
        ==> P(isum s f)`,
  ("@binding:Library/isum.ml:210:4:ISUM_CLOSED:0", {miz|!(P:int->bool) (f:A->int) (s:A->bool).
    (P:int->bool) ((int_of_num:num->int)0) /\
    (!(x:int) (y:int).
         (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
         ==> (P:int->bool) ((int_add:int->int->int) (x:int) (y:int))) /\
    (!(a:A). (a:A) IN (s:A->bool) ==> (P:int->bool) ((f:A->int) (a:A)))
    ==> (P:int->bool)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [1]
proof
  !(P:int->bool) (s:A->bool) (f:A->int).
      (!(a:A).
           (a:A) IN (s:A->bool) ==> (P:int->bool) ((f:A->int) (a:A)))
      ==> (!(x:int) (y:int).
               (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
               ==> (P:int->bool)
                   ((int_add:int->int->int) (x:int) (y:int)))
      ==> (P:int->bool) ((int_of_num:num->int)0)
      ==> (P:int->bool)
          ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [2]
  proof
    let P be int->bool;
    let s be A->bool;
    let f be A->int;
    assume !(a:A).
               (a:A) IN (s:A->bool)
               ==> (P:int->bool) ((f:A->int) (a:A)) [3];
    assume !(x:int) (y:int).
               (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
               ==> (P:int->bool)
                   ((int_add:int->int->int) (x:int) (y:int)) [4];
    assume (P:int->bool) ((int_of_num:num->int)0) [5];
    ((P:int->bool)
     ((neutral:(int->int->int)->int) (int_add:int->int->int)) /\
     (!(x:int) (y:int).
          (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
          ==> (P:int->bool) ((int_add:int->int->int) (x:int) (y:int)))
     ==> (!(f:A->int) (s:A->bool).
              (!(x:A).
                   (x:A) IN (s:A->bool) /\
                   ~((f:A->int) (x:A) =
                     (neutral:(int->int->int)->int)
                     (int_add:int->int->int))
                   ==> (P:int->bool) ((f:A->int) (x:A)))
              ==> (P:int->bool)
                  ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                   (int_add:int->int->int)
                   (s:A->bool)
                  (f:A->int))))
    ==> (P:int->bool)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [NEUTRAL_INT_ADD; GSYM isum]),5,4,3;
    (!(P:int->bool).
         (P:int->bool)
         ((neutral:(int->int->int)->int) (int_add:int->int->int)) /\
         (!(x:int) (y:int).
              (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
              ==> (P:int->bool)
                  ((int_add:int->int->int) (x:int) (y:int)))
         ==> (!(f:A->int) (s:A->bool).
                  (!(x:A).
                       (x:A) IN (s:A->bool) /\
                       ~((f:A->int) (x:A) =
                         (neutral:(int->int->int)->int)
                         (int_add:int->int->int))
                       ==> (P:int->bool) ((f:A->int) (x:A)))
                  ==> (P:int->bool)
                      ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                       (int_add:int->int->int)
                       (s:A->bool)
                      (f:A->int))))
    ==> (P:int->bool)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "P:int->bool")))),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (MATCH_MP ITERATE_CLOSED MONOIDAL_INT_ADD)),5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let ISUM_RELATED = Miz3_inline.prove
 (`!R (f:A->int) g s.
        R (&0) (&0) /\
        (!m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
        FINITE s /\ (!x. x IN s ==> R (f x) (g x))
        ==> R (isum s f) (isum s g)`,
  ("@binding:Library/isum.ml:218:4:ISUM_RELATED:0", {miz|!(R:int->int->bool) (f:A->int) (g:A->int) (s:A->bool).
    (R:int->int->bool) ((int_of_num:num->int)0)
    ((int_of_num:num->int)0) /\
    (!(m:int) (n:int) (m':int) (n':int).
         (R:int->int->bool) (m:int) (n:int) /\
         (R:int->int->bool) (m':int) (n':int)
         ==> (R:int->int->bool)
             ((int_add:int->int->int) (m:int) (m':int))
             ((int_add:int->int->int) (n:int) (n':int))) /\
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (R:int->int->bool) ((f:A->int) (x:A)) ((g:A->int) (x:A)))
    ==> (R:int->int->bool)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (g:A->int)) [1]
proof
  !(R:int->int->bool).
      (R:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_num:num->int)0)
      ==> (!(m:int) (n:int).
               (R:int->int->bool) (m:int) (n:int)
               ==> (!(m':int) (n':int).
                        (R:int->int->bool) (m':int) (n':int)
                        ==> (R:int->int->bool)
                            ((int_add:int->int->int) (m:int) (m':int))
                            ((int_add:int->int->int) (n:int) (n':int))))
      ==> (!(f:A->int) (g:A->int) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> (!(x:A).
                        (x:A) IN (s:A->bool)
                        ==> (R:int->int->bool) ((f:A->int) (x:A))
                            ((g:A->int) (x:A)))
               ==> (R:int->int->bool)
                   ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                   (f:A->int))
                   ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                   (g:A->int))) [2]
  proof
    let R be int->int->bool;
    (!(m:int) (n:int).
         (R:int->int->bool) (m:int) (n:int)
         ==> (!(m':int) (n':int).
                  (R:int->int->bool) (m':int) (n':int)
                  ==> (R:int->int->bool)
                      ((int_add:int->int->int) (m:int) (m':int))
                      ((int_add:int->int->int) (n:int) (n':int))))
    ==> (R:int->int->bool) ((int_of_num:num->int)0)
        ((int_of_num:num->int)0)
    ==> (!(f:A->int) (g:A->int) (s:A->bool).
             (FINITE:(A->bool)->bool) (s:A->bool)
             ==> (!(x:A).
                      (x:A) IN (s:A->bool)
                      ==> (R:int->int->bool) ((f:A->int) (x:A))
                          ((g:A->int) (x:A)))
             ==> (R:int->int->bool)
                 ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                 (f:A->int))
                 ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                 (g:A->int))) [3]
    proof
      assume !(m:int) (n:int).
                 (R:int->int->bool) (m:int) (n:int)
                 ==> (!(m':int) (n':int).
                          (R:int->int->bool) (m':int) (n':int)
                          ==> (R:int->int->bool)
                              ((int_add:int->int->int) (m:int)
                              (m':int))
                              ((int_add:int->int->int) (n:int)
                              (n':int))) [4];
      assume (R:int->int->bool) ((int_of_num:num->int)0)
             ((int_of_num:num->int)0) [5];
      ((!(x1:int) (y1:int) (x2:int) (y2:int).
            (R:int->int->bool) (x1:int) (x2:int) /\
            (R:int->int->bool) (y1:int) (y2:int)
            ==> (R:int->int->bool)
                ((int_add:int->int->int) (x1:int) (y1:int))
                ((int_add:int->int->int) (x2:int) (y2:int)))
       ==> (!(f:A->int) (g:A->int) (s:A->bool).
                (FINITE:(A->bool)->bool) (s:A->bool) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (R:int->int->bool) ((f:A->int) (x:A))
                         ((g:A->int) (x:A)))
                ==> (R:int->int->bool)
                    ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                    (f:A->int))
                    ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                    (g:A->int))))
      ==> (!(f:A->int) (g:A->int) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> (!(x:A).
                        (x:A) IN (s:A->bool)
                        ==> (R:int->int->bool) ((f:A->int) (x:A))
                            ((g:A->int) (x:A)))
               ==> (R:int->int->bool)
                   ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                   (f:A->int))
                   ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                   (g:A->int))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),5,4;
      ((R:int->int->bool)
       ((neutral:(int->int->int)->int) (int_add:int->int->int))
       ((neutral:(int->int->int)->int) (int_add:int->int->int)) /\
       (!(x1:int) (y1:int) (x2:int) (y2:int).
            (R:int->int->bool) (x1:int) (x2:int) /\
            (R:int->int->bool) (y1:int) (y2:int)
            ==> (R:int->int->bool)
                ((int_add:int->int->int) (x1:int) (y1:int))
                ((int_add:int->int->int) (x2:int) (y2:int)))
       ==> (!(f:A->int) (g:A->int) (s:A->bool).
                (FINITE:(A->bool)->bool) (s:A->bool) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (R:int->int->bool) ((f:A->int) (x:A))
                         ((g:A->int) (x:A)))
                ==> (R:int->int->bool)
                    ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                     (int_add:int->int->int)
                     (s:A->bool)
                    (f:A->int))
                    ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                     (int_add:int->int->int)
                     (s:A->bool)
                    (g:A->int))))
      ==> (!(f:A->int) (g:A->int) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> (!(x:A).
                        (x:A) IN (s:A->bool)
                        ==> (R:int->int->bool) ((f:A->int) (x:A))
                            ((g:A->int) (x:A)))
               ==> (R:int->int->bool)
                   ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                   (f:A->int))
                   ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                   (g:A->int))) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM isum; NEUTRAL_INT_ADD]),5,4,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPEC (parse_term "R:int->int->bool")
     (MATCH_MP ITERATE_RELATED MONOIDAL_INT_ADD))),5,4,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT DISCH_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let ISUM_CLOSED_NONEMPTY = Miz3_inline.prove
 (`!P f:A->int s.
        FINITE s /\ ~(s = {}) /\
        (!x y. P x /\ P y ==> P(x + y)) /\ (!a. a IN s ==> P(f a))
        ==> P(isum s f)`,
  ("@binding:Library/isum.ml:230:4:ISUM_CLOSED_NONEMPTY:0", {miz|!(P:int->bool) (f:A->int) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    ~((s:A->bool) = {}) /\
    (!(x:int) (y:int).
         (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
         ==> (P:int->bool) ((int_add:int->int->int) (x:int) (y:int))) /\
    (!(a:A). (a:A) IN (s:A->bool) ==> (P:int->bool) ((f:A->int) (a:A)))
    ==> (P:int->bool)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [1]
proof
  !(P:int->bool) (s:A->bool) (f:A->int).
      (!(a:A).
           (a:A) IN (s:A->bool) ==> (P:int->bool) ((f:A->int) (a:A)))
      ==> (!(x:int) (y:int).
               (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
               ==> (P:int->bool)
                   ((int_add:int->int->int) (x:int) (y:int)))
      ==> ~((s:A->bool) = {})
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (P:int->bool)
          ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [2]
  proof
    let P be int->bool;
    let s be A->bool;
    let f be A->int;
    assume !(a:A).
               (a:A) IN (s:A->bool)
               ==> (P:int->bool) ((f:A->int) (a:A)) [3];
    assume !(x:int) (y:int).
               (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
               ==> (P:int->bool)
                   ((int_add:int->int->int) (x:int) (y:int)) [4];
    assume ~((s:A->bool) = {}) [5];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [6];
    ((!(x:int) (y:int).
          (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
          ==> (P:int->bool) ((int_add:int->int->int) (x:int) (y:int)))
     ==> (!(f:A->int) (s:A->bool).
              (FINITE:(A->bool)->bool) (s:A->bool) /\
              ~((s:A->bool) = {}) /\
              (!(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (P:int->bool) ((f:A->int) (x:A)))
              ==> (P:int->bool)
                  ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                   (int_add:int->int->int)
                   (s:A->bool)
                  (f:A->int))))
    ==> (P:int->bool)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [NEUTRAL_INT_ADD; GSYM isum]),6,5,4,3;
    (!(P:int->bool).
         (!(x:int) (y:int).
              (P:int->bool) (x:int) /\ (P:int->bool) (y:int)
              ==> (P:int->bool)
                  ((int_add:int->int->int) (x:int) (y:int)))
         ==> (!(f:A->int) (s:A->bool).
                  (FINITE:(A->bool)->bool) (s:A->bool) /\
                  ~((s:A->bool) = {}) /\
                  (!(x:A).
                       (x:A) IN (s:A->bool)
                       ==> (P:int->bool) ((f:A->int) (x:A)))
                  ==> (P:int->bool)
                      ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                       (int_add:int->int->int)
                       (s:A->bool)
                      (f:A->int))))
    ==> (P:int->bool)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int)) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "P:int->bool")))),6,5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (MATCH_MP ITERATE_CLOSED_NONEMPTY MONOIDAL_INT_ADD)),6,5,4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let ISUM_RELATED_NONEMPTY = Miz3_inline.prove
 (`!R (f:A->int) g s.
        (!m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
        FINITE s /\ ~(s = {}) /\ (!x. x IN s ==> R (f x) (g x))
        ==> R (isum s f) (isum s g)`,
  ("@binding:Library/isum.ml:240:4:ISUM_RELATED_NONEMPTY:0", {miz|!(R:int->int->bool) (f:A->int) (g:A->int) (s:A->bool).
    (!(m:int) (n:int) (m':int) (n':int).
         (R:int->int->bool) (m:int) (n:int) /\
         (R:int->int->bool) (m':int) (n':int)
         ==> (R:int->int->bool)
             ((int_add:int->int->int) (m:int) (m':int))
             ((int_add:int->int->int) (n:int) (n':int))) /\
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    ~((s:A->bool) = {}) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (R:int->int->bool) ((f:A->int) (x:A)) ((g:A->int) (x:A)))
    ==> (R:int->int->bool)
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (f:A->int))
        ((isum:(A->bool)->(A->int)->int) (s:A->bool) (g:A->int)) [1]
proof
  !(R:int->int->bool).
      (!(m:int) (n:int).
           (R:int->int->bool) (m:int) (n:int)
           ==> (!(m':int) (n':int).
                    (R:int->int->bool) (m':int) (n':int)
                    ==> (R:int->int->bool)
                        ((int_add:int->int->int) (m:int) (m':int))
                        ((int_add:int->int->int) (n:int) (n':int))))
      ==> (!(f:A->int) (g:A->int) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> ~((s:A->bool) = {})
               ==> (!(x:A).
                        (x:A) IN (s:A->bool)
                        ==> (R:int->int->bool) ((f:A->int) (x:A))
                            ((g:A->int) (x:A)))
               ==> (R:int->int->bool)
                   ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                   (f:A->int))
                   ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                   (g:A->int))) [2]
  proof
    let R be int->int->bool;
    (!(m:int) (n:int).
         (R:int->int->bool) (m:int) (n:int)
         ==> (!(m':int) (n':int).
                  (R:int->int->bool) (m':int) (n':int)
                  ==> (R:int->int->bool)
                      ((int_add:int->int->int) (m:int) (m':int))
                      ((int_add:int->int->int) (n:int) (n':int))))
    ==> (!(f:A->int) (g:A->int) (s:A->bool).
             (FINITE:(A->bool)->bool) (s:A->bool)
             ==> ~((s:A->bool) = {})
             ==> (!(x:A).
                      (x:A) IN (s:A->bool)
                      ==> (R:int->int->bool) ((f:A->int) (x:A))
                          ((g:A->int) (x:A)))
             ==> (R:int->int->bool)
                 ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                 (f:A->int))
                 ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                 (g:A->int))) [3]
    proof
      assume !(m:int) (n:int).
                 (R:int->int->bool) (m:int) (n:int)
                 ==> (!(m':int) (n':int).
                          (R:int->int->bool) (m':int) (n':int)
                          ==> (R:int->int->bool)
                              ((int_add:int->int->int) (m:int)
                              (m':int))
                              ((int_add:int->int->int) (n:int)
                              (n':int))) [4];
      ((!(x1:int) (y1:int) (x2:int) (y2:int).
            (R:int->int->bool) (x1:int) (x2:int) /\
            (R:int->int->bool) (y1:int) (y2:int)
            ==> (R:int->int->bool)
                ((int_add:int->int->int) (x1:int) (y1:int))
                ((int_add:int->int->int) (x2:int) (y2:int)))
       ==> (!(f:A->int) (g:A->int) (s:A->bool).
                (FINITE:(A->bool)->bool) (s:A->bool) /\
                ~((s:A->bool) = {}) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (R:int->int->bool) ((f:A->int) (x:A))
                         ((g:A->int) (x:A)))
                ==> (R:int->int->bool)
                    ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                    (f:A->int))
                    ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                    (g:A->int))))
      ==> (!(f:A->int) (g:A->int) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> ~((s:A->bool) = {})
               ==> (!(x:A).
                        (x:A) IN (s:A->bool)
                        ==> (R:int->int->bool) ((f:A->int) (x:A))
                            ((g:A->int) (x:A)))
               ==> (R:int->int->bool)
                   ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                   (f:A->int))
                   ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                   (g:A->int))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
      ((!(x1:int) (y1:int) (x2:int) (y2:int).
            (R:int->int->bool) (x1:int) (x2:int) /\
            (R:int->int->bool) (y1:int) (y2:int)
            ==> (R:int->int->bool)
                ((int_add:int->int->int) (x1:int) (y1:int))
                ((int_add:int->int->int) (x2:int) (y2:int)))
       ==> (!(f:A->int) (g:A->int) (s:A->bool).
                (FINITE:(A->bool)->bool) (s:A->bool) /\
                ~((s:A->bool) = {}) /\
                (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (R:int->int->bool) ((f:A->int) (x:A))
                         ((g:A->int) (x:A)))
                ==> (R:int->int->bool)
                    ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                     (int_add:int->int->int)
                     (s:A->bool)
                    (f:A->int))
                    ((iterate:(int->int->int)->(A->bool)->(A->int)->int)
                     (int_add:int->int->int)
                     (s:A->bool)
                    (g:A->int))))
      ==> (!(f:A->int) (g:A->int) (s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> ~((s:A->bool) = {})
               ==> (!(x:A).
                        (x:A) IN (s:A->bool)
                        ==> (R:int->int->bool) ((f:A->int) (x:A))
                            ((g:A->int) (x:A)))
               ==> (R:int->int->bool)
                   ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                   (f:A->int))
                   ((isum:(A->bool)->(A->int)->int) (s:A->bool)
                   (g:A->int))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GSYM isum; NEUTRAL_INT_ADD]),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPEC (parse_term "R:int->int->bool")
     (MATCH_MP ITERATE_RELATED_NONEMPTY MONOIDAL_INT_ADD))),4,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT DISCH_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Expand "isum (m..n) f" where m and n are numerals.                        *)
(* ------------------------------------------------------------------------- *)

let EXPAND_ISUM_CONV =
  let [pth_0; pth_1; pth_2] = (CONJUNCTS o prove)
   (`(n < m ==> isum(m..n) f = &0) /\
     isum(m..m) f = f m /\
     (m <= n ==> isum (m..n) f = f m + isum (m + 1..n) f)`,
    REWRITE_TAC[ISUM_CLAUSES_LEFT; ISUM_SING_NUMSEG; ISUM_TRIV_NUMSEG])
  and ns_tm = `..` and f_tm = `f:num->int`
  and m_tm = `m:num` and n_tm = `n:num` in
  let rec conv tm =
    let smn,ftm = dest_comb tm in
    let s,mn = dest_comb smn in
    if not(is_const s && fst(dest_const s) = "isum")
    then failwith "EXPAND_ISUM_CONV" else
    let mtm,ntm = dest_binop ns_tm mn in
    let m = dest_numeral mtm and n = dest_numeral ntm in
    if n </ m then
      let th1 = INST [ftm,f_tm; mtm,m_tm; ntm,n_tm] pth_0 in
      MP th1 (EQT_ELIM(NUM_LT_CONV(lhand(concl th1))))
    else if n =/ m then CONV_RULE (RAND_CONV(TRY_CONV BETA_CONV))
                                 (INST [ftm,f_tm; mtm,m_tm] pth_1)
    else
      let th1 = INST [ftm,f_tm; mtm,m_tm; ntm,n_tm] pth_2 in
      let th2 = MP th1 (EQT_ELIM(NUM_LE_CONV(lhand(concl th1)))) in
      CONV_RULE (RAND_CONV(COMB2_CONV (RAND_CONV(TRY_CONV BETA_CONV))
       (LAND_CONV(LAND_CONV NUM_ADD_CONV) THENC conv))) th2 in
  conv;;

(* ------------------------------------------------------------------------- *)
(* Extend the congruences.                                                   *)
(* ------------------------------------------------------------------------- *)

let th = Miz3_inline.prove
 (`(!f g s.   (!x. x IN s ==> f(x) = g(x))
              ==> isum s (\i. f(i)) = isum s g) /\
   (!f g a b. (!i. a <= i /\ i <= b ==> f(i) = g(i))
              ==> isum(a..b) (\i. f(i)) = isum(a..b) g) /\
   (!f g p.   (!x. p x ==> f x = g x)
              ==> isum {y | p y} (\i. f(i)) = isum {y | p y} g)`,
  ("@binding:Library/isum.ml:286:9:__miz3_local_13144:0", {miz|((((/\) :bool->bool->bool)
  (((!) :((?143738->int)->bool)->bool)
   (\(f :?143738->int).
    (((!) :((?143738->int)->bool)->bool)
     (\(g :?143738->int).
      (((!) :((?143738->bool)->bool)->bool)
       (\(s :?143738->bool).
        ((((==>) :bool->bool->bool)
          (((!) :(?143738->bool)->bool)
           (\(x :?143738).
            ((((==>) :bool->bool->bool)
              ((((IN) :?143738->(?143738->bool)->bool) (x :?143738))
               (s :?143738->bool)))
             ((((=) :int->int->bool) ((f :?143738->int) (x :?143738)))
              ((g :?143738->int) (x :?143738)))))))
         ((((=) :int->int->bool)
           (((isum :(?143738->bool)->(?143738->int)->int)
             (s :?143738->bool))
            (\(i :?143738). ((f :?143738->int) (i :?143738)))))
          (((isum :(?143738->bool)->(?143738->int)->int)
            (s :?143738->bool)) (g :?143738->int)))))))))))
 ((((/\) :bool->bool->bool)
   (((!) :((num->int)->bool)->bool)
    (\(f :num->int).
     (((!) :((num->int)->bool)->bool)
      (\(g :num->int).
       (((!) :(num->bool)->bool)
        (\(a :num).
         (((!) :(num->bool)->bool)
          (\(b :num).
           ((((==>) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(i :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((<=) :num->num->bool) (a :num)) (i :num)))
                  ((((<=) :num->num->bool) (i :num)) (b :num))))
                ((((=) :int->int->bool) ((f :num->int) (i :num)))
                 ((g :num->int) (i :num)))))))
            ((((=) :int->int->bool)
              (((isum :(num->bool)->(num->int)->int)
                ((((..) :num->num->num->bool) (a :num)) (b :num)))
               (\(i :num). ((f :num->int) (i :num)))))
             (((isum :(num->bool)->(num->int)->int)
               ((((..) :num->num->num->bool) (a :num)) (b :num)))
              (g :num->int)))))))))))))
  (((!) :((?143856->int)->bool)->bool)
   (\(f :?143856->int).
    (((!) :((?143856->int)->bool)->bool)
     (\(g :?143856->int).
      (((!) :((?143856->bool)->bool)->bool)
       (\(p :?143856->bool).
        ((((==>) :bool->bool->bool)
          (((!) :(?143856->bool)->bool)
           (\(x :?143856).
            ((((==>) :bool->bool->bool)
              ((p :?143856->bool) (x :?143856)))
             ((((=) :int->int->bool) ((f :?143856->int) (x :?143856)))
              ((g :?143856->int) (x :?143856)))))))
         ((((=) :int->int->bool)
           (((isum :(?143856->bool)->(?143856->int)->int)
             ((GSPEC :(?143856->bool)->?143856->bool)
              (\(v :?143856).
               (((?) :(?143856->bool)->bool)
                (\(y :?143856).
                 ((((SETSPEC :?143856->bool->?143856->bool)
                    (v :?143856)) ((p :?143856->bool) (y :?143856)))
                  (y :?143856)))))))
            (\(i :?143856). ((f :?143856->int) (i :?143856)))))
          (((isum :(?143856->bool)->(?143856->int)->int)
            ((GSPEC :(?143856->bool)->?143856->bool)
             (\(v :?143856).
              (((?) :(?143856->bool)->bool)
               (\(y :?143856).
                ((((SETSPEC :?143856->bool->?143856->bool)
                   (v :?143856)) ((p :?143856->bool) (y :?143856)))
                 (y :?143856))))))) (g :?143856->int)))))))))))) [1]
proof
  !(f:?143738->int) (g:?143738->int) (s:?143738->bool).
      (!(x:?143738).
           (x:?143738) IN (s:?143738->bool)
           ==> (f:?143738->int) (x:?143738) =
               (g:?143738->int) (x:?143738))
      ==> (isum:(?143738->bool)->(?143738->int)->int) (s:?143738->bool)
          (\(i:?143738). (f:?143738->int) (i:?143738)) =
          (isum:(?143738->bool)->(?143738->int)->int) (s:?143738->bool)
          (g:?143738->int) [2]
  proof
    let f g be ?143738->int;
    let s be ?143738->bool;
    assume !(x:?143738).
               (x:?143738) IN (s:?143738->bool)
               ==> (f:?143738->int) (x:?143738) =
                   (g:?143738->int) (x:?143738) [3];
    !(x:?143738).
        (x:?143738) IN (s:?143738->bool)
        ==> (\(i:?143738). (f:?143738->int) (i:?143738)) (x:?143738) =
            (g:?143738->int) (x:?143738) [4]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG])),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC ISUM_EQ),3,4;
  !(f:num->int) (g:num->int) (a:num) (b:num).
      (!(i:num).
           (a:num) <= (i:num) /\ (i:num) <= (b:num)
           ==> (f:num->int) (i:num) = (g:num->int) (i:num))
      ==> (isum:(num->bool)->(num->int)->int) ((a:num)..(b:num))
          (\(i:num). (f:num->int) (i:num)) =
          (isum:(num->bool)->(num->int)->int) ((a:num)..(b:num))
          (g:num->int) [5]
  proof
    let f g be num->int;
    let a b be num;
    assume !(i:num).
               (a:num) <= (i:num) /\ (i:num) <= (b:num)
               ==> (f:num->int) (i:num) = (g:num->int) (i:num) [6];
    !(x:num).
        (x:num) IN (a:num)..(b:num)
        ==> (\(i:num). (f:num->int) (i:num)) (x:num) =
            (g:num->int) (x:num) [7]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG])),6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC ISUM_EQ),6,7;
  (((!) :((?143856->int)->bool)->bool)
   (\(f :?143856->int).
    (((!) :((?143856->int)->bool)->bool)
     (\(g :?143856->int).
      (((!) :((?143856->bool)->bool)->bool)
       (\(p :?143856->bool).
        ((((==>) :bool->bool->bool)
          (((!) :(?143856->bool)->bool)
           (\(x :?143856).
            ((((==>) :bool->bool->bool)
              ((p :?143856->bool) (x :?143856)))
             ((((=) :int->int->bool) ((f :?143856->int) (x :?143856)))
              ((g :?143856->int) (x :?143856)))))))
         ((((=) :int->int->bool)
           (((isum :(?143856->bool)->(?143856->int)->int)
             ((GSPEC :(?143856->bool)->?143856->bool)
              (\(v :?143856).
               (((?) :(?143856->bool)->bool)
                (\(y :?143856).
                 ((((SETSPEC :?143856->bool->?143856->bool)
                    (v :?143856)) ((p :?143856->bool) (y :?143856)))
                  (y :?143856)))))))
            (\(i :?143856). ((f :?143856->int) (i :?143856)))))
          (((isum :(?143856->bool)->(?143856->int)->int)
            ((GSPEC :(?143856->bool)->?143856->bool)
             (\(v :?143856).
              (((?) :(?143856->bool)->bool)
               (\(y :?143856).
                ((((SETSPEC :?143856->bool->?143856->bool)
                   (v :?143856)) ((p :?143856->bool) (y :?143856)))
                 (y :?143856))))))) (g :?143856->int)))))))))) [8]
  proof
    let f g be ?143856->int;
    let p be ?143856->bool;
    assume !(x:?143856).
               (p:?143856->bool) (x:?143856)
               ==> (f:?143856->int) (x:?143856) =
                   (g:?143856->int) (x:?143856) [9];
    !(x:?143856).
        (x:?143856) IN {(y:?143856) | (p:?143856->bool) (y:?143856)}
        ==> (\(i:?143856). (f:?143856->int) (i:?143856)) (x:?143856) =
            (g:?143856->int) (x:?143856) [10]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG])),9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC ISUM_EQ),9,10;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,5,8;
|miz})) in
  extend_basic_congs (map SPEC_ALL (CONJUNCTS th));;

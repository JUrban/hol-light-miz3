(* ========================================================================= *)
(* Define integer sums, with most theorems derived automatically.            *)
(* ========================================================================= *)

let ISUM_SUPPORT = Miz3_inline.prove
 (`!f s. isum (support (+) f s) f = isum s f`,
  ("@binding:Library/isum.ml:5:4:ISUM_SUPPORT:0", {miz|!(f:?142951->int) s. (isum (support (+) f s) f = isum s f) by REWRITE_TAC [isum; ITERATE_SUPPORT];
|miz}));;

let int_isum = Miz3_inline.prove
 (`!f:A->int s. real_of_int(isum s f) = sum s (\x. real_of_int(f x))`,
  ("@binding:Library/isum.ml:9:4:int_isum:0", {miz|!(f:A->int) s. (real_of_int (isum s f) = sum s (\x. real_of_int (f x))) by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (thenl_
                       (then_
                          (then_
                             (then_ (REPEAT GEN_TAC)
                                (REWRITE_TAC [sum; isum]))
                             (ONCE_REWRITE_TAC [ITERATE_EXPAND_CASES]))
                          (SUBGOAL_THEN
                             `support(+) (\x:A. real_of_int(f x)) s = support(+) f s`
                             SUBST1_TAC))
                       [then_
                          (REWRITE_TAC
                             [support; NEUTRAL_REAL_ADD; NEUTRAL_INT_ADD])
                          (REWRITE_TAC [GSYM int_of_num_th; GSYM int_eq]);
                       ALL_TAC]) COND_CASES_TAC)
                 (ASM_REWRITE_TAC
                    [NEUTRAL_REAL_ADD; NEUTRAL_INT_ADD; int_of_num_th]))
              (POP_ASSUM MP_TAC))
           (SPEC_TAC
              (`support(+) (f:A->int) s`,
                `s:A->bool`)))
        (MATCH_MP_TAC FINITE_INDUCT_STRONG))
     (SIMP_TAC [ITERATE_CLAUSES; MONOIDAL_INT_ADD; MONOIDAL_REAL_ADD]))
  (SIMP_TAC [NEUTRAL_INT_ADD; NEUTRAL_REAL_ADD; int_of_num_th; int_add_th]);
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
real_of_int (if b then x else y) =
(if b then real_of_int x else real_of_int y) by then_ COND_CASES_TAC (REWRITE_TAC []);
|miz}))
  and compose_th = Miz3_inline.prove
   (`(\x. real_of_int((f o g) x)) = (\x. real_of_int(f x)) o g`,
    ("@binding:Library/isum.ml:38:19:__miz3_local_1636:0", {miz|parameter f be ?143044->int;
parameter g be ?143039->?143044;
(\x. real_of_int ((f o g) x)) = (\x. real_of_int (f x)) o g by REWRITE_TAC [o_DEF];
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

let CARD_EQ_ISUM = (Miz3_inline.theorem "@binding:Library/isum.ml:89:4:CARD_EQ_ISUM:0" {miz|(!(s :A->bool).
 FINITE s ==> (int_of_num (CARD s)) = isum s (\x. (int_of_num 1))) [1] by ACCEPT_TAC (INT_OF_REAL_THM CARD_EQ_SUM);
|miz});;
let INT_SUB_POW = (Miz3_inline.theorem "@binding:Library/isum.ml:90:4:INT_SUB_POW:0" {miz|!x y n.
    1 <= n
    ==> int_sub (int_pow x n) (int_pow y n) =
        int_mul (int_sub x y)
        (isum (0..n - 1)
        (\i. int_mul (int_pow x i) (int_pow y (n - 1 - i)))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_SUB_POW);
|miz});;
let ISUM_0 = (Miz3_inline.theorem "@binding:Library/isum.ml:91:4:ISUM_0:0" {miz|(!(s :A->bool). isum s (\n. (int_of_num 0)) = (int_of_num 0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_0);
|miz});;
let ISUM_ABS = (Miz3_inline.theorem "@binding:Library/isum.ml:92:4:ISUM_ABS:0" {miz|!f (s :A->bool).
    FINITE (s :A->bool)
    ==> int_le (int_abs (isum (s :A->bool) f))
        (isum (s :A->bool) (\x. int_abs (f x))) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_ABS);
|miz});;
let ISUM_ABS_BOUND = (Miz3_inline.theorem "@binding:Library/isum.ml:93:4:ISUM_ABS_BOUND:0" {miz|(!(s :A->bool).
 !f b.
     FINITE s /\ (!x. x IN s ==> int_le (int_abs (f x)) b)
     ==> int_le (int_abs (isum s f)) (int_mul (int_of_num (CARD s)) b)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_ABS_BOUND);
|miz});;
let ISUM_ABS_LE = (Miz3_inline.theorem "@binding:Library/isum.ml:94:4:ISUM_ABS_LE:0" {miz|!f g (s :A->bool).
    FINITE (s :A->bool) /\
    (!x. x IN (s :A->bool) ==> int_le (int_abs (f x)) (g x))
    ==> int_le (int_abs (isum (s :A->bool) f)) (isum (s :A->bool) g) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_ABS_LE);
|miz});;
let ISUM_ABS_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:95:4:ISUM_ABS_NUMSEG:0" {miz|!f m n.
    int_le (int_abs (isum (m..n) f)) (isum (m..n) (\i. int_abs (f i))) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_ABS_NUMSEG);
|miz});;
let ISUM_ADD = (Miz3_inline.theorem "@binding:Library/isum.ml:96:4:ISUM_ADD:0" {miz|!f g (s :A->bool).
    FINITE (s :A->bool)
    ==> isum (s :A->bool) (\x. int_add (f x) (g x)) =
        int_add (isum (s :A->bool) f) (isum (s :A->bool) g) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_ADD);
|miz});;
let ISUM_ADD_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:97:4:ISUM_ADD_NUMSEG:0" {miz|!f g m n.
    isum (m..n) (\i. int_add (f i) (g i)) =
    int_add (isum (m..n) f) (isum (m..n) g) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_ADD_NUMSEG);
|miz});;
let ISUM_ADD_SPLIT = (Miz3_inline.theorem "@binding:Library/isum.ml:98:4:ISUM_ADD_SPLIT:0" {miz|!f m n p.
    m <= n + 1
    ==> isum (m..n + p) f =
        int_add (isum (m..n) f) (isum (n + 1..n + p) f) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_ADD_SPLIT);
|miz});;
let ISUM_BIJECTION = (Miz3_inline.theorem "@binding:Library/isum.ml:99:4:ISUM_BIJECTION:0" {miz|!f p s.
    (!(x :A). x IN s ==> p x IN s) /\
    (!y. y IN s ==> (?!(x :A). x IN s /\ p x = y))
    ==> isum s f = isum s (f o p) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_BIJECTION);
|miz});;
let ISUM_BOUND = (Miz3_inline.theorem "@binding:Library/isum.ml:100:4:ISUM_BOUND:0" {miz|(!(s :A->bool).
 !f b.
     FINITE s /\ (!x. x IN s ==> int_le (f x) b)
     ==> int_le (isum s f) (int_mul (int_of_num (CARD s)) b)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_BOUND);
|miz});;
let ISUM_BOUND_LT = (Miz3_inline.theorem "@binding:Library/isum.ml:101:4:ISUM_BOUND_LT:0" {miz|(!(s :A->bool).
 !f b.
     FINITE s /\
     (!x. x IN s ==> int_le (f x) b) /\
     (?x. x IN s /\ int_lt (f x) b)
     ==> int_lt (isum s f) (int_mul (int_of_num (CARD s)) b)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_BOUND_LT);
|miz});;
let ISUM_BOUND_LT_ALL = (Miz3_inline.theorem "@binding:Library/isum.ml:102:4:ISUM_BOUND_LT_ALL:0" {miz|(!(s :A->bool).
 !f b.
     FINITE s /\ ~(s = {}) /\ (!x. x IN s ==> int_lt (f x) b)
     ==> int_lt (isum s f) (int_mul (int_of_num (CARD s)) b)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_BOUND_LT_ALL);
|miz});;
let ISUM_CASES = (Miz3_inline.theorem "@binding:Library/isum.ml:103:4:ISUM_CASES:0" {miz|(!(s :A->bool).
 !P f g.
     FINITE s
     ==> isum s (\x. if P x then f x else g x) =
         int_add (isum {x | x IN s /\ P x} f)
         (isum {x | x IN s /\ ~P x} g)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_CASES);
|miz});;
let ISUM_CLAUSES_LEFT = (Miz3_inline.theorem "@binding:Library/isum.ml:104:4:ISUM_CLAUSES_LEFT:0" {miz|!f m n. m <= n ==> isum (m..n) f = int_add (f m) (isum (m + 1..n) f) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_CLAUSES_LEFT);
|miz});;
let ISUM_CLAUSES_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:105:4:ISUM_CLAUSES_NUMSEG:0" {miz|parameter f be num->int;
(!m. isum (m..0) f = (if m = 0 then f 0 else (int_of_num 0))) /\
(!m n.
     isum (m..SUC n) f =
     (if m <= SUC n
      then int_add (isum (m..n) f) (f (SUC n))
      else isum (m..n) f)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_CLAUSES_NUMSEG);
|miz});;
let ISUM_CLAUSES_RIGHT = (Miz3_inline.theorem "@binding:Library/isum.ml:106:4:ISUM_CLAUSES_RIGHT:0" {miz|!f m n.
    0 < n /\ m <= n
    ==> isum (m..n) f = int_add (isum (m..n - 1) f) (f n) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_CLAUSES_RIGHT);
|miz});;
let ISUM_COMBINE_L = (Miz3_inline.theorem "@binding:Library/isum.ml:107:4:ISUM_COMBINE_L:0" {miz|!f m n p.
    0 < n /\ m <= n /\ n <= p + 1
    ==> int_add (isum (m..n - 1) f) (isum (n..p) f) = isum (m..p) f [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_COMBINE_L);
|miz});;
let ISUM_COMBINE_R = (Miz3_inline.theorem "@binding:Library/isum.ml:108:4:ISUM_COMBINE_R:0" {miz|!f m n p.
    m <= n + 1 /\ n <= p
    ==> int_add (isum (m..n) f) (isum (n + 1..p) f) = isum (m..p) f [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_COMBINE_R);
|miz});;
let ISUM_CONST = (Miz3_inline.theorem "@binding:Library/isum.ml:109:4:ISUM_CONST:0" {miz|!c (s :A->bool).
    FINITE (s :A->bool)
    ==> isum (s :A->bool) (\n. c) =
        int_mul (int_of_num (CARD (s :A->bool))) c [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_CONST);
|miz});;
let ISUM_CONST_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:110:4:ISUM_CONST_NUMSEG:0" {miz|!c m n. isum (m..n) (\n. c) = int_mul (int_of_num ((n + 1) - m)) c [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_CONST_NUMSEG);
|miz});;
let ISUM_DELETE = (Miz3_inline.theorem "@binding:Library/isum.ml:111:4:ISUM_DELETE:0" {miz|!f (s :A->bool) a.
    FINITE (s :A->bool) /\ a IN (s :A->bool)
    ==> isum ((s :A->bool) DELETE a) f =
        int_sub (isum (s :A->bool) f) (f a) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_DELETE);
|miz});;
let ISUM_DELETE_CASES = (Miz3_inline.theorem "@binding:Library/isum.ml:112:4:ISUM_DELETE_CASES:0" {miz|!f (s :A->bool) a.
    FINITE (s :A->bool)
    ==> isum ((s :A->bool) DELETE a) f =
        (if a IN (s :A->bool)
         then int_sub (isum (s :A->bool) f) (f a)
         else isum (s :A->bool) f) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_DELETE_CASES);
|miz});;
let ISUM_DELTA = (Miz3_inline.theorem "@binding:Library/isum.ml:113:4:ISUM_DELTA:0" {miz|parameter b be int;
(!(s :A->bool).
 !a.
     isum s (\x. if x = a then b else (int_of_num 0)) =
     (if a IN s then b else (int_of_num 0))) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_DELTA);
|miz});;
let ISUM_DIFF = (Miz3_inline.theorem "@binding:Library/isum.ml:114:4:ISUM_DIFF:0" {miz|!f (s :A->bool) t.
    FINITE (s :A->bool) /\ t SUBSET (s :A->bool)
    ==> isum ((s :A->bool) DIFF t) f =
        int_sub (isum (s :A->bool) f) (isum t f) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_DIFF);
|miz});;
let ISUM_DIFFS = (Miz3_inline.theorem "@binding:Library/isum.ml:115:4:ISUM_DIFFS:0" {miz|parameter f be num->int;
!m n.
    isum (m..n) (\k. int_sub (f k) (f (k + 1))) =
    (if m <= n then int_sub (f m) (f (n + 1)) else (int_of_num 0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_DIFFS);
|miz});;
let ISUM_EQ = (Miz3_inline.theorem "@binding:Library/isum.ml:116:4:ISUM_EQ:0" {miz|!f g s. (!(x :A). x IN s ==> f x = g x) ==> isum s f = isum s g [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_EQ);
|miz});;
let ISUM_EQ_0 = (Miz3_inline.theorem "@binding:Library/isum.ml:117:4:ISUM_EQ_0:0" {miz|!f s.
    (!(x :A). x IN s ==> f x = (int_of_num 0))
    ==> isum s f = (int_of_num 0) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_EQ_0);
|miz});;
let ISUM_EQ_0_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:118:4:ISUM_EQ_0_NUMSEG:0" {miz|!f m n.
    (!i. m <= i /\ i <= n ==> f i = (int_of_num 0))
    ==> isum (m..n) f = (int_of_num 0) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_EQ_0_NUMSEG);
|miz});;
let ISUM_EQ_GENERAL = (Miz3_inline.theorem "@binding:Library/isum.ml:119:4:ISUM_EQ_GENERAL:0" {miz|!s t f g h.
    (!(y :B). y IN t ==> (?!(x :A). x IN s /\ h x = y)) /\
    (!(x :A). x IN s ==> h x IN t /\ g (h x) = f x)
    ==> isum s f = isum t g [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_EQ_GENERAL);
|miz});;
let ISUM_EQ_GENERAL_INVERSES = (Miz3_inline.theorem "@binding:Library/isum.ml:120:4:ISUM_EQ_GENERAL_INVERSES:0" {miz|!s t f g h (k :B->A).
    (!y. y IN t ==> (k :B->A) y IN s /\ h ((k :B->A) y) = y) /\
    (!x. x IN s ==> h x IN t /\ (k :B->A) (h x) = x /\ g (h x) = f x)
    ==> isum s f = isum t g [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_EQ_GENERAL_INVERSES);
|miz});;
let ISUM_EQ_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:121:4:ISUM_EQ_NUMSEG:0" {miz|!f g m n.
    (!i. m <= i /\ i <= n ==> f i = g i)
    ==> isum (m..n) f = isum (m..n) g [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_EQ_NUMSEG);
|miz});;
let ISUM_EQ_SUPERSET = (Miz3_inline.theorem "@binding:Library/isum.ml:122:4:ISUM_EQ_SUPERSET:0" {miz|parameter g be A->int;
!f s t.
    FINITE t /\
    t SUBSET s /\
    (!x. x IN t ==> f x = g x) /\
    (!x. x IN s /\ ~(x IN t) ==> f x = (int_of_num 0))
    ==> isum s f = isum t g [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_EQ_SUPERSET);
|miz});;
let ISUM_GROUP = (Miz3_inline.theorem "@binding:Library/isum.ml:123:4:ISUM_GROUP:0" {miz|(!(f :A->B).
 !g s t.
     FINITE s /\ IMAGE f s SUBSET t
     ==> isum t (\y. isum {x | x IN s /\ f x = y} g) = isum s g) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_GROUP);
|miz});;
let ISUM_IMAGE = (Miz3_inline.theorem "@binding:Library/isum.ml:124:4:ISUM_IMAGE:0" {miz|(!(f :A->B).
 !g s.
     (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
     ==> isum (IMAGE f s) g = isum s (g o f)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_IMAGE);
|miz});;
let ISUM_IMAGE_GEN = (Miz3_inline.theorem "@binding:Library/isum.ml:125:4:ISUM_IMAGE_GEN:0" {miz|(!(f :A->B).
 !g s.
     FINITE s
     ==> isum s g =
         isum (IMAGE f s) (\y. isum {x | x IN s /\ f x = y} g)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_IMAGE_GEN);
|miz});;
let ISUM_IMAGE_LE = (Miz3_inline.theorem "@binding:Library/isum.ml:126:4:ISUM_IMAGE_LE:0" {miz|!f (g :B->int) (s :A->bool).
    FINITE (s :A->bool) /\
    (!x.
         x IN (s :A->bool)
         ==> int_le (int_of_num 0) ((g :B->int) (f x)))
    ==> int_le (isum (IMAGE f (s :A->bool)) (g :B->int))
        (isum (s :A->bool) ((g :B->int) o f)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_IMAGE_LE);
|miz});;
let ISUM_IMAGE_NONZERO = (Miz3_inline.theorem "@binding:Library/isum.ml:127:4:ISUM_IMAGE_NONZERO:0" {miz|!d (i :A->B) s.
    FINITE s /\
    (!x y.
         x IN s /\ y IN s /\ ~(x = y) /\ (i :A->B) x = (i :A->B) y
         ==> d ((i :A->B) x) = (int_of_num 0))
    ==> isum (IMAGE (i :A->B) s) d = isum s (d o (i :A->B)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_IMAGE_NONZERO);
|miz});;
let ISUM_INCL_EXCL = (Miz3_inline.theorem "@binding:Library/isum.ml:128:4:ISUM_INCL_EXCL:0" {miz|(!(s :A->bool).
 !t f.
     FINITE s /\ FINITE t
     ==> int_add (isum s f) (isum t f) =
         int_add (isum (s UNION t) f) (isum (s INTER t) f)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_INCL_EXCL);
|miz});;
let ISUM_INJECTION = (Miz3_inline.theorem "@binding:Library/isum.ml:129:4:ISUM_INJECTION:0" {miz|!f p (s :A->bool).
    FINITE (s :A->bool) /\
    (!x. x IN (s :A->bool) ==> p x IN (s :A->bool)) /\
    (!x y.
         x IN (s :A->bool) /\ y IN (s :A->bool) /\ p x = p y ==> x = y)
    ==> isum (s :A->bool) (f o p) = isum (s :A->bool) f [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_INJECTION);
|miz});;
let ISUM_LE = (Miz3_inline.theorem "@binding:Library/isum.ml:130:4:ISUM_LE:0" {miz|!f g (s :A->bool).
    FINITE (s :A->bool) /\
    (!x. x IN (s :A->bool) ==> int_le (f x) (g x))
    ==> int_le (isum (s :A->bool) f) (isum (s :A->bool) g) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_LE);
|miz});;
let ISUM_LE_INCLUDED = (Miz3_inline.theorem "@binding:Library/isum.ml:131:4:ISUM_LE_INCLUDED:0" {miz|!f g (s :A->bool) (t :B->bool) i.
    FINITE (s :A->bool) /\
    FINITE (t :B->bool) /\
    (!y. y IN (t :B->bool) ==> int_le (int_of_num 0) (g y)) /\
    (!x.
         x IN (s :A->bool)
         ==> (?y. y IN (t :B->bool) /\ i y = x /\ int_le (f x) (g y)))
    ==> int_le (isum (s :A->bool) f) (isum (t :B->bool) g) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_LE_INCLUDED);
|miz});;
let ISUM_LE_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:132:4:ISUM_LE_NUMSEG:0" {miz|!f g m n.
    (!i. m <= i /\ i <= n ==> int_le (f i) (g i))
    ==> int_le (isum (m..n) f) (isum (m..n) g) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_LE_NUMSEG);
|miz});;
let ISUM_LMUL = (Miz3_inline.theorem "@binding:Library/isum.ml:133:4:ISUM_LMUL:0" {miz|!f c (s :A->bool).
    isum (s :A->bool) (\x. int_mul c (f x)) =
    int_mul c (isum (s :A->bool) f) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_LMUL);
|miz});;
let ISUM_LT = (Miz3_inline.theorem "@binding:Library/isum.ml:134:4:ISUM_LT:0" {miz|!f g (s :A->bool).
    FINITE (s :A->bool) /\
    (!x. x IN (s :A->bool) ==> int_le (f x) (g x)) /\
    (?x. x IN (s :A->bool) /\ int_lt (f x) (g x))
    ==> int_lt (isum (s :A->bool) f) (isum (s :A->bool) g) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_LT);
|miz});;
let ISUM_LT_ALL = (Miz3_inline.theorem "@binding:Library/isum.ml:135:4:ISUM_LT_ALL:0" {miz|!f g (s :A->bool).
    FINITE (s :A->bool) /\
    ~((s :A->bool) = {}) /\
    (!x. x IN (s :A->bool) ==> int_lt (f x) (g x))
    ==> int_lt (isum (s :A->bool) f) (isum (s :A->bool) g) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_LT_ALL);
|miz});;
let ISUM_MULTICOUNT = (Miz3_inline.theorem "@binding:Library/isum.ml:136:4:ISUM_MULTICOUNT:0" {miz|!R (s :A->bool) (t :B->bool) k.
    FINITE (s :A->bool) /\
    FINITE (t :B->bool) /\
    (!j.
         j IN (t :B->bool)
         ==> CARD {i | i IN (s :A->bool) /\ R i j} = k)
    ==> isum (s :A->bool)
        (\i. (int_of_num (CARD {j | j IN (t :B->bool) /\ R i j}))) =
        (int_of_num (k * CARD (t :B->bool))) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_MULTICOUNT);
|miz});;
let ISUM_MULTICOUNT_GEN = (Miz3_inline.theorem "@binding:Library/isum.ml:137:4:ISUM_MULTICOUNT_GEN:0" {miz|!R (s :A->bool) (t :B->bool) k.
    FINITE (s :A->bool) /\
    FINITE (t :B->bool) /\
    (!j.
         j IN (t :B->bool)
         ==> CARD {i | i IN (s :A->bool) /\ R i j} = k j)
    ==> isum (s :A->bool)
        (\i. (int_of_num (CARD {j | j IN (t :B->bool) /\ R i j}))) =
        isum (t :B->bool) (\i. (int_of_num (k i))) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_MULTICOUNT_GEN);
|miz});;
let ISUM_NEG = (Miz3_inline.theorem "@binding:Library/isum.ml:138:4:ISUM_NEG:0" {miz|!f (s :A->bool).
    isum (s :A->bool) (\x. int_neg (f x)) =
    int_neg (isum (s :A->bool) f) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_NEG);
|miz});;
let ISUM_OFFSET = (Miz3_inline.theorem "@binding:Library/isum.ml:139:4:ISUM_OFFSET:0" {miz|!p f m n. isum (m + p..n + p) f = isum (m..n) (\i. f (i + p)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_OFFSET);
|miz});;
let ISUM_OFFSET_0 = (Miz3_inline.theorem "@binding:Library/isum.ml:140:4:ISUM_OFFSET_0:0" {miz|!f m n. m <= n ==> isum (m..n) f = isum (0..n - m) (\i. f (i + m)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_OFFSET_0);
|miz});;
let ISUM_PARTIAL_PRE = (Miz3_inline.theorem "@binding:Library/isum.ml:141:4:ISUM_PARTIAL_PRE:0" {miz|!f g m n.
    isum (m..n) (\k. int_mul (f k) (int_sub (g k) (g (k - 1)))) =
    (if m <= n
     then int_sub
          (int_sub (int_mul (f (n + 1)) (g n))
          (int_mul (f m) (g (m - 1))))
          (isum (m..n) (\k. int_mul (g k) (int_sub (f (k + 1)) (f k))))
     else (int_of_num 0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_PARTIAL_PRE);
|miz});;
let ISUM_PARTIAL_SUC = (Miz3_inline.theorem "@binding:Library/isum.ml:142:4:ISUM_PARTIAL_SUC:0" {miz|!f g m n.
    isum (m..n) (\k. int_mul (f k) (int_sub (g (k + 1)) (g k))) =
    (if m <= n
     then int_sub
          (int_sub (int_mul (f (n + 1)) (g (n + 1)))
          (int_mul (f m) (g m)))
          (isum (m..n)
          (\k. int_mul (g (k + 1)) (int_sub (f (k + 1)) (f k))))
     else (int_of_num 0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_PARTIAL_SUC);
|miz});;
let ISUM_POS_BOUND = (Miz3_inline.theorem "@binding:Library/isum.ml:143:4:ISUM_POS_BOUND:0" {miz|!f b (s :A->bool).
    FINITE (s :A->bool) /\
    (!x. x IN (s :A->bool) ==> int_le (int_of_num 0) (f x)) /\
    int_le (isum (s :A->bool) f) b
    ==> (!x. x IN (s :A->bool) ==> int_le (f x) b) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_POS_BOUND);
|miz});;
let ISUM_POS_EQ_0 = (Miz3_inline.theorem "@binding:Library/isum.ml:144:4:ISUM_POS_EQ_0:0" {miz|!f (s :A->bool).
    FINITE (s :A->bool) /\
    (!x. x IN (s :A->bool) ==> int_le (int_of_num 0) (f x)) /\
    isum (s :A->bool) f = (int_of_num 0)
    ==> (!x. x IN (s :A->bool) ==> f x = (int_of_num 0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_POS_EQ_0);
|miz});;
let ISUM_POS_EQ_0_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:145:4:ISUM_POS_EQ_0_NUMSEG:0" {miz|!f m n.
    (!p. m <= p /\ p <= n ==> int_le (int_of_num 0) (f p)) /\
    isum (m..n) f = (int_of_num 0)
    ==> (!p. m <= p /\ p <= n ==> f p = (int_of_num 0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_POS_EQ_0_NUMSEG);
|miz});;
let ISUM_POS_LE = (Miz3_inline.theorem "@binding:Library/isum.ml:146:4:ISUM_POS_LE:0" {miz|parameter f be A->int;
!s.
    (!x. x IN s ==> int_le (int_of_num 0) (f x))
    ==> int_le (int_of_num 0) (isum s f) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_POS_LE);
|miz});;
let ISUM_POS_LE_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:147:4:ISUM_POS_LE_NUMSEG:0" {miz|!m n f.
    (!p. m <= p /\ p <= n ==> int_le (int_of_num 0) (f p))
    ==> int_le (int_of_num 0) (isum (m..n) f) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_POS_LE_NUMSEG);
|miz});;
let ISUM_RESTRICT = (Miz3_inline.theorem "@binding:Library/isum.ml:148:4:ISUM_RESTRICT:0" {miz|!f (s :A->bool).
    FINITE (s :A->bool)
    ==> isum (s :A->bool)
        (\x. if x IN (s :A->bool) then f x else (int_of_num 0)) =
        isum (s :A->bool) f [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_RESTRICT);
|miz});;
let ISUM_RESTRICT_SET = (Miz3_inline.theorem "@binding:Library/isum.ml:149:4:ISUM_RESTRICT_SET:0" {miz|!P s f.
    isum {(x :A) | (x :A) IN s /\ P (x :A)} f =
    isum s (\(x :A). if P x then f x else (int_of_num 0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_RESTRICT_SET);
|miz});;
let ISUM_RMUL = (Miz3_inline.theorem "@binding:Library/isum.ml:150:4:ISUM_RMUL:0" {miz|!f c (s :A->bool).
    isum (s :A->bool) (\x. int_mul (f x) c) =
    int_mul (isum (s :A->bool) f) c [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_RMUL);
|miz});;
let ISUM_SING = (Miz3_inline.theorem "@binding:Library/isum.ml:151:4:ISUM_SING:0" {miz|!f (x :A). isum {(x :A)} f = f (x :A) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SING);
|miz});;
let ISUM_SING_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:152:4:ISUM_SING_NUMSEG:0" {miz|!f n. isum (n..n) f = f n [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SING_NUMSEG);
|miz});;
let ISUM_SUB = (Miz3_inline.theorem "@binding:Library/isum.ml:153:4:ISUM_SUB:0" {miz|!f g (s :A->bool).
    FINITE (s :A->bool)
    ==> isum (s :A->bool) (\x. int_sub (f x) (g x)) =
        int_sub (isum (s :A->bool) f) (isum (s :A->bool) g) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SUB);
|miz});;
let ISUM_SUBSET = (Miz3_inline.theorem "@binding:Library/isum.ml:154:4:ISUM_SUBSET:0" {miz|(!(u :A->bool).
 !v f.
     FINITE u /\
     FINITE v /\
     (!x. x IN u DIFF v ==> int_le (f x) (int_of_num 0)) /\
     (!x. x IN v DIFF u ==> int_le (int_of_num 0) (f x))
     ==> int_le (isum u f) (isum v f)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SUBSET);
|miz});;
let ISUM_SUBSET_SIMPLE = (Miz3_inline.theorem "@binding:Library/isum.ml:155:4:ISUM_SUBSET_SIMPLE:0" {miz|!u (v :A->bool) f.
    FINITE (v :A->bool) /\
    u SUBSET (v :A->bool) /\
    (!x. x IN (v :A->bool) DIFF u ==> int_le (int_of_num 0) (f x))
    ==> int_le (isum u f) (isum (v :A->bool) f) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SUBSET_SIMPLE);
|miz});;
let ISUM_SUB_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:156:4:ISUM_SUB_NUMSEG:0" {miz|!f g m n.
    isum (m..n) (\i. int_sub (f i) (g i)) =
    int_sub (isum (m..n) f) (isum (m..n) g) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SUB_NUMSEG);
|miz});;
let ISUM_ISUM_RESTRICT = (Miz3_inline.theorem "@binding:Library/isum.ml:157:4:ISUM_ISUM_RESTRICT:0" {miz|!R f (s :A->bool) (t :B->bool).
    FINITE (s :A->bool) /\ FINITE (t :B->bool)
    ==> isum (s :A->bool)
        (\x. isum {y | y IN (t :B->bool) /\ R x y} (f x)) =
        isum (t :B->bool)
        (\y. isum {x | x IN (s :A->bool) /\ R x y} (\x. f x y)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SUM_RESTRICT);
|miz});;
let ISUM_SUPERSET = (Miz3_inline.theorem "@binding:Library/isum.ml:158:4:ISUM_SUPERSET:0" {miz|!f (u :A->bool) v.
    (u :A->bool) SUBSET v /\
    (!x. x IN v /\ ~(x IN (u :A->bool)) ==> f x = (int_of_num 0))
    ==> isum v f = isum (u :A->bool) f [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SUPERSET);
|miz});;
let ISUM_SWAP = (Miz3_inline.theorem "@binding:Library/isum.ml:159:4:ISUM_SWAP:0" {miz|!f (s :A->bool) (t :B->bool).
    FINITE (s :A->bool) /\ FINITE (t :B->bool)
    ==> isum (s :A->bool) (\i. isum (t :B->bool) (f i)) =
        isum (t :B->bool) (\j. isum (s :A->bool) (\i. f i j)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SWAP);
|miz});;
let ISUM_SWAP_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:160:4:ISUM_SWAP_NUMSEG:0" {miz|!a b c d f.
    isum (a..b) (\i. isum (c..d) (f i)) =
    isum (c..d) (\j. isum (a..b) (\i. f i j)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_SWAP_NUMSEG);
|miz});;
let ISUM_TRIV_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:161:4:ISUM_TRIV_NUMSEG:0" {miz|!f m n. n < m ==> isum (m..n) f = (int_of_num 0) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_TRIV_NUMSEG);
|miz});;
let ISUM_UNION = (Miz3_inline.theorem "@binding:Library/isum.ml:162:4:ISUM_UNION:0" {miz|!f (s :A->bool) t.
    FINITE (s :A->bool) /\ FINITE t /\ DISJOINT (s :A->bool) t
    ==> isum ((s :A->bool) UNION t) f =
        int_add (isum (s :A->bool) f) (isum t f) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_UNION);
|miz});;
let ISUM_UNIONS_NONZERO = (Miz3_inline.theorem "@binding:Library/isum.ml:163:4:ISUM_UNIONS_NONZERO:0" {miz|!f (s :(A->bool)->bool).
    FINITE (s :(A->bool)->bool) /\
    (!t. t IN (s :(A->bool)->bool) ==> FINITE t) /\
    (!t1 t2 x.
         t1 IN (s :(A->bool)->bool) /\
         t2 IN (s :(A->bool)->bool) /\
         ~(t1 = t2) /\
         x IN t1 /\
         x IN t2
         ==> f x = (int_of_num 0))
    ==> isum (UNIONS (s :(A->bool)->bool)) f =
        isum (s :(A->bool)->bool) (\t. isum t f) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_UNIONS_NONZERO);
|miz});;
let ISUM_UNION_EQ = (Miz3_inline.theorem "@binding:Library/isum.ml:164:4:ISUM_UNION_EQ:0" {miz|parameter f be A->int;
!s t u.
    FINITE u /\ s INTER t = {} /\ s UNION t = u
    ==> int_add (isum s f) (isum t f) = isum u f [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_UNION_EQ);
|miz});;
let ISUM_UNION_LZERO = (Miz3_inline.theorem "@binding:Library/isum.ml:165:4:ISUM_UNION_LZERO:0" {miz|!f u (v :A->bool).
    FINITE (v :A->bool) /\
    (!x. x IN u /\ ~(x IN (v :A->bool)) ==> f x = (int_of_num 0))
    ==> isum (u UNION (v :A->bool)) f = isum (v :A->bool) f [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_UNION_LZERO);
|miz});;
let ISUM_UNION_NONZERO = (Miz3_inline.theorem "@binding:Library/isum.ml:166:4:ISUM_UNION_NONZERO:0" {miz|!f (s :A->bool) t.
    FINITE (s :A->bool) /\
    FINITE t /\
    (!x. x IN (s :A->bool) INTER t ==> f x = (int_of_num 0))
    ==> isum ((s :A->bool) UNION t) f =
        int_add (isum (s :A->bool) f) (isum t f) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_UNION_NONZERO);
|miz});;
let ISUM_UNION_RZERO = (Miz3_inline.theorem "@binding:Library/isum.ml:167:4:ISUM_UNION_RZERO:0" {miz|!f (u :A->bool) v.
    FINITE (u :A->bool) /\
    (!x. x IN v /\ ~(x IN (u :A->bool)) ==> f x = (int_of_num 0))
    ==> isum ((u :A->bool) UNION v) f = isum (u :A->bool) f [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_UNION_RZERO);
|miz});;
let ISUM_ZERO_EXISTS = (Miz3_inline.theorem "@binding:Library/isum.ml:168:4:ISUM_ZERO_EXISTS:0" {miz|!u (s :A->bool).
    FINITE (s :A->bool) /\ isum (s :A->bool) u = (int_of_num 0)
    ==> (!i. i IN (s :A->bool) ==> u i = (int_of_num 0)) \/
        (?j k.
             j IN (s :A->bool) /\
             int_lt (u j) (int_of_num 0) /\
             k IN (s :A->bool) /\
             int_gt (u k) (int_of_num 0)) [1] by ACCEPT_TAC (INT_OF_REAL_THM SUM_ZERO_EXISTS);
|miz});;
let REAL_OF_NUM_ISUM = (Miz3_inline.theorem "@binding:Library/isum.ml:169:4:REAL_OF_NUM_ISUM:0" {miz|!f (s :A->bool).
    FINITE (s :A->bool)
    ==> (int_of_num (nsum (s :A->bool) f)) =
        isum (s :A->bool) (\x. (int_of_num (f x))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_SUM);
|miz});;
let REAL_OF_NUM_ISUM_NUMSEG = (Miz3_inline.theorem "@binding:Library/isum.ml:170:4:REAL_OF_NUM_ISUM_NUMSEG:0" {miz|!f m n.
    (int_of_num (nsum (m..n) f)) = isum (m..n) (\i. (int_of_num (f i))) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_OF_NUM_SUM_NUMSEG);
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
  ("@binding:Library/isum.ml:181:4:ISUM_ISUM_PRODUCT:0", {miz|!s (t:A->B->bool) x. (FINITE s /\ (forall i. i IN s ==> FINITE (t i))
==> isum s (\i. isum (t i) (x i)) =
    isum {i,j | i IN s /\ j IN t i} (\(i,j). x i j))
proof
  (monoidal :(int->int->int)->bool) (+) [sufficient2] by REWRITE_TAC [MONOIDAL_INT_ADD];
  forall s t (x :A->B->int).
      FINITE s /\ (forall i. i IN s ==> FINITE (t i))
      ==> iterate (+) s (\i. iterate (+) (t i) ((x :A->B->int) i)) =
          iterate (+) {i,j | i IN s /\ j IN t i}
          (\(i,j). (x :A->B->int) i j) [sufficient] by MATCH_MP_TAC ITERATE_ITERATE_PRODUCT, sufficient2;
qed by REWRITE_TAC [isum], sufficient;
|miz}));;

let ADMISSIBLE_ISUM = Miz3_inline.prove
 (`!(<<) p:(B->C)->P->bool s:P->A h a b.
        admissible(<<) (\f (k,x). a(x) <= k /\ k <= b(x) /\ p f x)
                       (\(k,x). s x) (\f (k,x). h f x k)
   ==> admissible(<<) p s (\f x. isum(a(x)..b(x)) (h f x))`,
  ("@binding:Library/isum.ml:189:4:ADMISSIBLE_ISUM:0", {miz|!(v:B->A->bool) (p:(B->C)->P->bool) s h a b. (admissible v (\f (k,x). a x <= k /\ k <= b x /\ p f x) (\(k,x). s x)
(\f (k,x). h f x k)
==> admissible v p s (\f x. isum (a x..b x) (h f x)))
proof
  now [sufficient2]
    let p be (B->C)->P->bool;
    let << be B->A->bool;
    let s be P->A;
    let f g be B->C;
    let a b be P->num;
    let h be (B->C)->P->num->int;
    let a' be P;
    assume forall f g p1 p2.
        (a p2 <= p1 /\ p1 <= b p2 /\ p f p2) /\
        (a p2 <= p1 /\ p1 <= b p2 /\ p g p2) /\
        (forall z. z << s p2 ==> f z = g z)
        ==> h f p2 p1 = h g p2 p1 [hyp];
    assume p f a' [hyp2];
    assume p g a' [hyp3];
    assume forall z. z << s a' ==> f z = g z [hyp4];
    thus isum (a a'..b a') (h f a') = isum (a a'..b a') (h g a')
    proof
      forall i. a a' <= i /\ i <= b a' ==> h f a' i = h g a' i [sufficient3] by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4;
    qed by MATCH_MP_TAC ISUM_EQ_NUMSEG, sufficient3;
  end;
  (!(v :B->A->bool).
   (!(p :(B->C)->P->bool).
    forall s h a b.
        (forall f g p1 p2.
             (a p2 <= p1 /\ p1 <= b p2 /\ p f p2) /\
             (a p2 <= p1 /\ p1 <= b p2 /\ p g p2) /\
             (forall z. v z (s p2) ==> f z = g z)
             ==> h f p2 p1 = h g p2 p1)
        ==> (forall f g a'.
                 p f a' /\ p g a' /\ (forall z. v z (s a') ==> f z = g z)
                 ==> isum (a a'..b a') (h f a') =
                     isum (a a'..b a') (h g a')))) [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [admissible; FORALL_PAIR_THM], sufficient;
|miz}));;

let INT_SUB_POW_L1 = Miz3_inline.prove
 (`!x n. 1 <= n ==> &1 - x pow n = (&1 - x) * isum (0..n - 1) (\i. x pow i)`,
  ("@binding:Library/isum.ml:197:4:INT_SUB_POW_L1:0", {miz|forall x n.
    1 <= n ==> &1 - x pow n = (&1 - x) * isum (0..n - 1) (\i. x pow i) by SIMP_TAC [INT_OF_REAL_THM REAL_SUB_POW_L1; ETA_AX];
|miz}));;

let INT_SUB_POW_R1 = Miz3_inline.prove
 (`!x n. 1 <= n ==> x pow n - &1 = (x - &1) * isum (0..n - 1) (\i. x pow i)`,
  ("@binding:Library/isum.ml:201:4:INT_SUB_POW_R1:0", {miz|forall x n.
    1 <= n ==> x pow n - &1 = (x - &1) * isum (0..n - 1) (\i. x pow i) by SIMP_TAC [INT_OF_REAL_THM REAL_SUB_POW_R1; ETA_AX];
|miz}));;

let ISUM_UNIV = Miz3_inline.prove
 (`!f:A->int s. support (+) f (:A) SUBSET s ==> isum s f = isum (:A) f`,
  ("@binding:Library/isum.ml:205:4:ISUM_UNIV:0", {miz|!f s. (support (+) f (:A) SUBSET s ==> isum s f = isum (:A) f)
proof
  (monoidal :(int->int->int)->bool) (+) [sufficient2] by REWRITE_TAC [MONOIDAL_INT_ADD];
  (!(f :A->int).
   forall s.
       support (+) f (:A) SUBSET s
       ==> iterate (+) s f = iterate (+) (:A) f) [sufficient] by MATCH_MP_TAC ITERATE_UNIV, sufficient2;
qed by REWRITE_TAC [isum], sufficient;
|miz}));;

let ISUM_CLOSED = Miz3_inline.prove
 (`!P f:A->int s.
        P(&0) /\ (!x y. P x /\ P y ==> P(x + y)) /\ (!a. a IN s ==> P(f a))
        ==> P(isum s f)`,
  ("@binding:Library/isum.ml:210:4:ISUM_CLOSED:0", {miz|!P (f:A->int) s. (P (&0) /\
(forall x y. P x /\ P y ==> P (x + y)) /\
(forall a. a IN s ==> P (f a))
==> P (isum s f))
proof
  let P be int->bool;
  let f be A->int;
  let s be A->bool;
  assume P (&0) /\
  (forall x y. P x /\ P y ==> P (x + y)) /\
  (forall a. a IN s ==> P (f a)) [hyp];
  (forall P.
       P (neutral (+)) /\ (forall x y. P x /\ P y ==> P (x + y))
       ==> (!(f :A->int).
            forall s.
                (forall x. x IN s /\ ~(f x = neutral (+)) ==> P (f x))
                ==> P (iterate (+) s f)))
  ==> P (isum s (f :A->int)) [sufficient] by (DISCH_THEN ((o) MP_TAC (SPEC `P:int->bool`)) THEN ASM_SIMP_TAC [NEUTRAL_INT_ADD; GSYM isum]), hyp;
qed by MP_TAC (MATCH_MP ITERATE_CLOSED MONOIDAL_INT_ADD), hyp, sufficient;
|miz}));;

let ISUM_RELATED = Miz3_inline.prove
 (`!R (f:A->int) g s.
        R (&0) (&0) /\
        (!m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
        FINITE s /\ (!x. x IN s ==> R (f x) (g x))
        ==> R (isum s f) (isum s g)`,
  ("@binding:Library/isum.ml:218:4:ISUM_RELATED:0", {miz|!R (f:A->int) g s. (R (&0) (&0) /\
(forall m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
FINITE s /\
(forall x. x IN s ==> R (f x) (g x))
==> R (isum s f) (isum s g))
proof
  forall R.
      R (&0) (&0)
      ==> (forall m n.
               R m n ==> (forall m' n'. R m' n' ==> R (m + m') (n + n')))
      ==> (forall f g (s :A->bool).
               FINITE (s :A->bool)
               ==> (forall x. x IN (s :A->bool) ==> R (f x) (g x))
               ==> R (isum (s :A->bool) f) (isum (s :A->bool) g)) [sufficient]
  proof
    let R be int->int->bool;
    assume R (&0) (&0) [hyp];
    assume forall m n. R m n ==> (forall m' n'. R m' n' ==> R (m + m') (n + n')) [hyp2];
    (R (neutral (+)) (neutral (+)) /\
     (forall x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (x1 + y1) (x2 + y2))
     ==> (forall f g (s :A->bool).
              FINITE (s :A->bool) /\
              (forall x. x IN (s :A->bool) ==> R (f x) (g x))
              ==> R (iterate (+) (s :A->bool) f)
                  (iterate (+) (s :A->bool) g)))
    ==> (forall f g (s :A->bool).
             FINITE (s :A->bool)
             ==> (forall x. x IN (s :A->bool) ==> R (f x) (g x))
             ==> R (isum (s :A->bool) f) (isum (s :A->bool) g)) [sufficient2] by (ASM_REWRITE_TAC [GSYM isum; NEUTRAL_INT_ADD] THEN ASM_MESON_TAC []), hyp, hyp2;
  qed by MP_TAC
    (ISPEC `R:int->int->bool`
       (MATCH_MP ITERATE_RELATED MONOIDAL_INT_ADD)), hyp, hyp2, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let ISUM_CLOSED_NONEMPTY = Miz3_inline.prove
 (`!P f:A->int s.
        FINITE s /\ ~(s = {}) /\
        (!x y. P x /\ P y ==> P(x + y)) /\ (!a. a IN s ==> P(f a))
        ==> P(isum s f)`,
  ("@binding:Library/isum.ml:230:4:ISUM_CLOSED_NONEMPTY:0", {miz|!P (f:A->int) s. (FINITE s /\
~(s = {}) /\
(forall x y. P x /\ P y ==> P (x + y)) /\
(forall a. a IN s ==> P (f a))
==> P (isum s f))
proof
  let P be int->bool;
  let f be A->int;
  let s be A->bool;
  assume FINITE s /\
  ~(s = {}) /\
  (forall x y. P x /\ P y ==> P (x + y)) /\
  (forall a. a IN s ==> P (f a)) [hyp];
  (forall P.
       (forall x y. P x /\ P y ==> P (x + y))
       ==> (!(f :A->int).
            forall s.
                FINITE s /\ ~(s = {}) /\ (forall x. x IN s ==> P (f x))
                ==> P (iterate (+) s f)))
  ==> P (isum s (f :A->int)) [sufficient] by (DISCH_THEN ((o) MP_TAC (SPEC `P:int->bool`)) THEN ASM_SIMP_TAC [NEUTRAL_INT_ADD; GSYM isum]), hyp;
qed by MP_TAC (MATCH_MP ITERATE_CLOSED_NONEMPTY MONOIDAL_INT_ADD), hyp, sufficient;
|miz}));;

let ISUM_RELATED_NONEMPTY = Miz3_inline.prove
 (`!R (f:A->int) g s.
        (!m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
        FINITE s /\ ~(s = {}) /\ (!x. x IN s ==> R (f x) (g x))
        ==> R (isum s f) (isum s g)`,
  ("@binding:Library/isum.ml:240:4:ISUM_RELATED_NONEMPTY:0", {miz|!R (f:A->int) g s. ((forall m n m' n'. R m n /\ R m' n' ==> R (m + m') (n + n')) /\
FINITE s /\
~(s = {}) /\
(forall x. x IN s ==> R (f x) (g x))
==> R (isum s f) (isum s g))
proof
  forall R.
      (forall m n.
           R m n ==> (forall m' n'. R m' n' ==> R (m + m') (n + n')))
      ==> (forall f g (s :A->bool).
               FINITE (s :A->bool)
               ==> ~((s :A->bool) = {})
               ==> (forall x. x IN (s :A->bool) ==> R (f x) (g x))
               ==> R (isum (s :A->bool) f) (isum (s :A->bool) g)) [sufficient]
  proof
    let R be int->int->bool;
    assume forall m n. R m n ==> (forall m' n'. R m' n' ==> R (m + m') (n + n')) [hyp];
    ((forall x1 y1 x2 y2. R x1 x2 /\ R y1 y2 ==> R (x1 + y1) (x2 + y2))
     ==> (forall f g (s :A->bool).
              FINITE (s :A->bool) /\
              ~((s :A->bool) = {}) /\
              (forall x. x IN (s :A->bool) ==> R (f x) (g x))
              ==> R (iterate (+) (s :A->bool) f)
                  (iterate (+) (s :A->bool) g)))
    ==> (forall f g (s :A->bool).
             FINITE (s :A->bool)
             ==> ~((s :A->bool) = {})
             ==> (forall x. x IN (s :A->bool) ==> R (f x) (g x))
             ==> R (isum (s :A->bool) f) (isum (s :A->bool) g)) [sufficient2] by (ASM_REWRITE_TAC [GSYM isum; NEUTRAL_INT_ADD] THEN ASM_MESON_TAC []), hyp;
  qed by MP_TAC
    (ISPEC `R:int->int->bool`
       (MATCH_MP ITERATE_RELATED_NONEMPTY MONOIDAL_INT_ADD)), hyp, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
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
  ("@binding:Library/isum.ml:286:9:__miz3_local_13144:0", {miz|(forall f g s.
     (!(x :?143738). x IN s ==> f x = g x)
     ==> isum s (\i. f i) = isum s g) /\
(forall f g a b.
     (forall i. a <= i /\ i <= b ==> f i = g i)
     ==> isum (a..b) (\i. f i) = isum (a..b) g) /\
(forall f g (p :?143856->bool).
     (forall x. (p :?143856->bool) x ==> f x = g x)
     ==> isum {y | (p :?143856->bool) y} (\i. f i) =
         isum {y | (p :?143856->bool) y} g)
proof
  now [branch]
    let f g be ?143738->int;
    let s be ?143738->bool;
    assume forall x. x IN s ==> f x = g x [hyp];
    thus isum s (\i. f i) = isum s g
    proof
      forall x. x IN s ==> (\i. f i) x = g x [sufficient] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp;
    qed by MATCH_MP_TAC ISUM_EQ, sufficient;
  end;
  now [branch2]
    let f g be num->int;
    let a b be num;
    assume forall i. a <= i /\ i <= b ==> f i = g i [hyp2];
    thus isum (a..b) (\i. f i) = isum (a..b) g
    proof
      forall x. x IN a..b ==> (\i. f i) x = g x [sufficient2] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp2;
    qed by MATCH_MP_TAC ISUM_EQ, sufficient2;
  end;
  now [branch3]
    let f g be ?143856->int;
    let p be ?143856->bool;
    assume forall x. p x ==> f x = g x [hyp3];
    thus isum {y | p y} (\i. f i) = isum {y | p y} g
    proof
      forall x. x IN {y | p y} ==> (\i. f i) x = g x [sufficient3] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp3;
    qed by MATCH_MP_TAC ISUM_EQ, sufficient3;
  end;
qed by REPEAT STRIP_TAC, branch, branch2, branch3;
|miz})) in
  extend_basic_congs (map SPEC_ALL (CONJUNCTS th));;

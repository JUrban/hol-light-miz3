(* ========================================================================= *)
(* Syntactic definitions for "core HOL", including provability.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* HOL types. Just do the primitive ones for now.                            *)
(* ------------------------------------------------------------------------- *)

let type_INDUCT,type_RECURSION = define_type
  "type = Tyvar string
            | Bool
            | Ind
            | Fun type type";;

let type_DISTINCT = (Miz3_inline.theorem "@binding:Model/syntax.ml:15:4:type_DISTINCT:0" {miz|(!a. ~(Tyvar a = Bool)) /\
(!a. ~(Tyvar a = Ind)) /\
(!a a0' a1'. ~(Tyvar a = Fun a0' a1')) /\
~(Bool = Ind) /\
(!a0' a1'. ~(Bool = Fun a0' a1')) /\
(!a0' a1'. ~(Ind = Fun a0' a1')) [1] by ACCEPT_TAC (distinctness "type");
|miz});;

let type_INJ = (Miz3_inline.theorem "@binding:Model/syntax.ml:17:4:type_INJ:0" {miz|(!a a'. (Tyvar a = Tyvar a') = a = a') /\
(!a0 a1 a0' a1'. (Fun a0 a1 = Fun a0' a1') = (a0 = a0' /\ a1 = a1')) [1] by ACCEPT_TAC (injectivity "type");
|miz});;

let domain = define
  `domain (Fun s t) = s`;;

let codomain = define
  `codomain (Fun s t) = t`;;

(* ------------------------------------------------------------------------- *)
(* HOL terms. To avoid messing round with specification of the language,     *)
(* we just put "=" and "@" in as the only constants. For now...              *)
(* ------------------------------------------------------------------------- *)

let term_INDUCT,term_RECURSION = define_type
 "term = Var string type
       | Equal type | Select type
       | Comb term term
       | Abs string type term";;

let term_DISTINCT = (Miz3_inline.theorem "@binding:Model/syntax.ml:36:4:term_DISTINCT:0" {miz|(!a0 a1 a'. ~(Var a0 a1 = Equal a')) /\
(!a0 a1 a'. ~(Var a0 a1 = Select a')) /\
(!a0 a1 a0' a1'. ~(Var a0 a1 = Comb a0' a1')) /\
(!a0 a1 a0' a1' a2'. ~(Var a0 a1 = Abs a0' a1' a2')) /\
(!a a'. ~(Equal a = Select a')) /\
(!a a0' a1'. ~(Equal a = Comb a0' a1')) /\
(!a a0' a1' a2'. ~(Equal a = Abs a0' a1' a2')) /\
(!a a0' a1'. ~(Select a = Comb a0' a1')) /\
(!a a0' a1' a2'. ~(Select a = Abs a0' a1' a2')) /\
(!a0 a1 a0' a1' a2'. ~(Comb a0 a1 = Abs a0' a1' a2')) [1] by ACCEPT_TAC (distinctness "term");
|miz});;

let term_INJ = (Miz3_inline.theorem "@binding:Model/syntax.ml:38:4:term_INJ:0" {miz|(!a0 a1 a0' a1'. (Var a0 a1 = Var a0' a1') = (a0 = a0' /\ a1 = a1')) /\
(!a a'. (Equal a = Equal a') = a = a') /\
(!a a'. (Select a = Select a') = a = a') /\
(!a0 a1 a0' a1'. (Comb a0 a1 = Comb a0' a1') = (a0 = a0' /\ a1 = a1')) /\
(!a0 a1 a2 a0' a1' a2'.
     (Abs a0 a1 a2 = Abs a0' a1' a2') =
     (a0 = a0' /\ a1 = a1' /\ a2 = a2')) [1] by ACCEPT_TAC (injectivity "term");
|miz});;

(* ------------------------------------------------------------------------- *)
(* Typing judgements.                                                        *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("has_type",(12,"right"));;

let has_type_RULES,has_type_INDUCT,has_type_CASES = new_inductive_definition
  `(!n ty. (Var n ty) has_type ty) /\
   (!ty. (Equal ty) has_type (Fun ty (Fun ty Bool))) /\
   (!ty. (Select ty) has_type (Fun (Fun ty Bool) ty)) /\
   (!s t dty rty. s has_type (Fun dty rty) /\ t has_type dty
                  ==> (Comb s t) has_type rty) /\
   (!n dty t rty. t has_type rty ==> (Abs n dty t) has_type (Fun dty rty))`;;

let welltyped = new_definition
  `welltyped tm <=> ?ty. tm has_type ty`;;

let typeof = define
 `(typeof (Var n ty) = ty) /\
  (typeof (Equal ty) = Fun ty (Fun ty Bool)) /\
  (typeof (Select ty) = Fun (Fun ty Bool) ty) /\
  (typeof (Comb s t) = codomain (typeof s)) /\
  (typeof (Abs n ty t) = Fun ty (typeof t))`;;

let WELLTYPED_LEMMA = Miz3_inline.prove
 (`!tm ty. tm has_type ty ==> (typeof tm = ty)`,
  ("@binding:Model/syntax.ml:64:4:WELLTYPED_LEMMA:0", {miz|forall tm ty. tm has_type ty ==> typeof tm = ty
proof
  (forall n ty. typeof (Var n ty) = ty) /\
  (forall ty. typeof (Equal ty) = Fun ty (Fun ty Bool)) /\
  (forall ty. typeof (Select ty) = Fun (Fun ty Bool) ty) /\
  (forall s t dty rty.
       typeof s = Fun dty rty /\ typeof t = dty
       ==> typeof (Comb s t) = rty) /\
  (forall n dty t rty.
       typeof t = rty ==> typeof (Abs n dty t) = Fun dty rty) [sufficient] by SIMP_TAC [typeof; has_type_RULES; codomain];
qed by MATCH_MP_TAC has_type_INDUCT, sufficient;
|miz}));;

let WELLTYPED = Miz3_inline.prove
 (`!tm. welltyped tm <=> tm has_type (typeof tm)`,
  ("@binding:Model/syntax.ml:69:4:WELLTYPED:0", {miz|!(tm:term).
    (welltyped:term->bool) (tm:term) =
    ((tm:term) has_type (typeof:term->type) (tm:term)) [1]
proof
  !(tm:term).
      (?(ty:type). (tm:term) has_type (ty:type)) =
      ((tm:term) has_type (typeof:term->type) (tm:term)) [2]
    by MESON_TAC [WELLTYPED_LEMMA];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [welltyped]),2;
|miz}));;

let WELLTYPED_CLAUSES = Miz3_inline.prove
 (`(!n ty. welltyped(Var n ty)) /\
   (!ty. welltyped(Equal ty)) /\
   (!ty. welltyped(Select ty)) /\
   (!s t. welltyped (Comb s t) <=>
            welltyped s /\ welltyped t /\
            ?rty. typeof s = Fun (typeof t) rty) /\
   (!n ty t. welltyped (Abs n ty t) = welltyped t)`,
  ("@binding:Model/syntax.ml:73:4:WELLTYPED_CLAUSES:0", {miz|(forall n ty. welltyped (Var n ty)) /\
(forall ty. welltyped (Equal ty)) /\
(forall ty. welltyped (Select ty)) /\
(forall s t.
     welltyped (Comb s t) <=>
     welltyped s /\
     welltyped t /\
     (exists rty. typeof s = Fun (typeof t) rty)) /\
(forall n ty t. welltyped (Abs n ty t) <=> welltyped t)
proof
  now [branch]
    let n be (char)list;
    let ty be type;
    thus welltyped (Var n ty)
    proof
      exists ty'.
          (exists n'. Var n ty = Var n' ty') \/
          (exists ty''.
               Var n ty = Equal ty'' /\ ty' = Fun ty'' (Fun ty'' Bool)) \/
          (exists ty''.
               Var n ty = Select ty'' /\ ty' = Fun (Fun ty'' Bool) ty'') \/
          (exists s t dty.
               Var n ty = Comb s t /\
               s has_type Fun dty ty' /\
               t has_type dty) \/
          (exists n' dty t rty.
               Var n ty = Abs n' dty t /\ ty' = Fun dty rty /\ t has_type rty) [sufficient2] by (REWRITE_TAC [term_INJ; term_DISTINCT] THEN MESON_TAC [WELLTYPED; WELLTYPED_LEMMA]);
      exists ty'. Var n ty has_type ty' [sufficient] by orelse_ (GEN_REWRITE_TAC BINDER_CONV [has_type_CASES])
        (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [has_type_CASES]), sufficient2;
    qed by REWRITE_TAC [welltyped], sufficient;
  end;
  now [branch2]
    let ty be type;
    thus welltyped (Equal ty)
    proof
      exists ty'.
          (exists n. Equal ty = Var n ty') \/
          (exists ty''.
               Equal ty = Equal ty'' /\ ty' = Fun ty'' (Fun ty'' Bool)) \/
          (exists ty''.
               Equal ty = Select ty'' /\ ty' = Fun (Fun ty'' Bool) ty'') \/
          (exists s t dty.
               Equal ty = Comb s t /\
               s has_type Fun dty ty' /\
               t has_type dty) \/
          (exists n dty t rty.
               Equal ty = Abs n dty t /\ ty' = Fun dty rty /\ t has_type rty) [sufficient4] by (REWRITE_TAC [term_INJ; term_DISTINCT] THEN MESON_TAC [WELLTYPED; WELLTYPED_LEMMA]);
      exists ty'. Equal ty has_type ty' [sufficient3] by orelse_ (GEN_REWRITE_TAC BINDER_CONV [has_type_CASES])
        (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [has_type_CASES]), sufficient4;
    qed by REWRITE_TAC [welltyped], sufficient3;
  end;
  now [branch3]
    let ty be type;
    thus welltyped (Select ty)
    proof
      exists ty'.
          (exists n. Select ty = Var n ty') \/
          (exists ty''.
               Select ty = Equal ty'' /\ ty' = Fun ty'' (Fun ty'' Bool)) \/
          (exists ty''.
               Select ty = Select ty'' /\ ty' = Fun (Fun ty'' Bool) ty'') \/
          (exists s t dty.
               Select ty = Comb s t /\
               s has_type Fun dty ty' /\
               t has_type dty) \/
          (exists n dty t rty.
               Select ty = Abs n dty t /\ ty' = Fun dty rty /\ t has_type rty) [sufficient6] by (REWRITE_TAC [term_INJ; term_DISTINCT] THEN MESON_TAC [WELLTYPED; WELLTYPED_LEMMA]);
      exists ty'. Select ty has_type ty' [sufficient5] by orelse_ (GEN_REWRITE_TAC BINDER_CONV [has_type_CASES])
        (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [has_type_CASES]), sufficient6;
    qed by REWRITE_TAC [welltyped], sufficient5;
  end;
  now [branch4]
    let s t be term;
    thus welltyped (Comb s t) <=>
    welltyped s /\
    welltyped t /\
    (exists rty. typeof s = Fun (typeof t) rty)
    proof
      (exists ty.
           (exists n. Comb s t = Var n ty) \/
           (exists ty'. Comb s t = Equal ty' /\ ty = Fun ty' (Fun ty' Bool)) \/
           (exists ty'. Comb s t = Select ty' /\ ty = Fun (Fun ty' Bool) ty') \/
           (exists s' t' dty.
                Comb s t = Comb s' t' /\
                s' has_type Fun dty ty /\
                t' has_type dty) \/
           (exists n dty t' rty.
                Comb s t = Abs n dty t' /\
                ty = Fun dty rty /\
                t' has_type rty)) <=>
      (exists ty. s has_type ty) /\
      (exists ty. t has_type ty) /\
      (exists rty. typeof s = Fun (typeof t) rty) [sufficient8] by (REWRITE_TAC [term_INJ; term_DISTINCT] THEN MESON_TAC [WELLTYPED; WELLTYPED_LEMMA]);
      (exists ty. Comb s t has_type ty) <=>
      (exists ty. s has_type ty) /\
      (exists ty. t has_type ty) /\
      (exists rty. typeof s = Fun (typeof t) rty) [sufficient7] by orelse_ (GEN_REWRITE_TAC BINDER_CONV [has_type_CASES])
        (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [has_type_CASES]), sufficient8;
    qed by REWRITE_TAC [welltyped], sufficient7;
  end;
  now [branch5]
    let n be (char)list;
    let ty be type;
    let t be term;
    thus welltyped (Abs n ty t) <=> welltyped t
    proof
      (exists ty'.
           (exists n'. Abs n ty t = Var n' ty') \/
           (exists ty''.
                Abs n ty t = Equal ty'' /\ ty' = Fun ty'' (Fun ty'' Bool)) \/
           (exists ty''.
                Abs n ty t = Select ty'' /\ ty' = Fun (Fun ty'' Bool) ty'') \/
           (exists s t' dty.
                Abs n ty t = Comb s t' /\
                s has_type Fun dty ty' /\
                t' has_type dty) \/
           (exists n' dty t' rty.
                Abs n ty t = Abs n' dty t' /\
                ty' = Fun dty rty /\
                t' has_type rty)) <=>
      (exists ty. t has_type ty) [sufficient10] by (REWRITE_TAC [term_INJ; term_DISTINCT] THEN MESON_TAC [WELLTYPED; WELLTYPED_LEMMA]);
      (exists ty'. Abs n ty t has_type ty') <=> (exists ty. t has_type ty) [sufficient9] by orelse_ (GEN_REWRITE_TAC BINDER_CONV [has_type_CASES])
        (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [has_type_CASES]), sufficient10;
    qed by REWRITE_TAC [welltyped], sufficient9;
  end;
qed by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Since equations are important, a bit of derived syntax.                   *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("===",(18,"right"));;

let equation = new_definition
 `(s === t) = Comb (Comb (Equal(typeof s)) s) t`;;

let EQUATION_HAS_TYPE_BOOL = Miz3_inline.prove
 (`!s t. (s === t) has_type Bool
         <=> welltyped s /\ welltyped t /\ (typeof s = typeof t)`,
  ("@binding:Model/syntax.ml:96:4:EQUATION_HAS_TYPE_BOOL:0", {miz|forall s t.
    s === t has_type Bool <=>
    welltyped s /\ welltyped t /\ typeof s = typeof t
proof
  forall s t.
      (exists dty.
           Comb (Equal (typeof s)) s has_type Fun dty Bool /\
           t has_type dty) <=>
      welltyped s /\ welltyped t /\ typeof s = typeof t [sufficient5]
  proof
    let s t be term;
    (exists dty.
         (exists dty'.
              ((exists n.
                    Equal (typeof s) = Var n (Fun dty' (Fun dty Bool))) \/
               (exists ty.
                    Equal (typeof s) = Equal ty /\
                    Fun dty' (Fun dty Bool) = Fun ty (Fun ty Bool)) \/
               (exists ty.
                    Equal (typeof s) = Select ty /\
                    Fun dty' (Fun dty Bool) = Fun (Fun ty Bool) ty) \/
               (exists s' t dty''.
                    Equal (typeof s) = Comb s' t /\
                    s' has_type Fun dty'' (Fun dty' (Fun dty Bool)) /\
                    t has_type dty'') \/
               (exists n dty'' t rty.
                    Equal (typeof s) = Abs n dty'' t /\
                    Fun dty' (Fun dty Bool) = Fun dty'' rty /\
                    t has_type rty)) /\
              s has_type dty') /\
         t has_type dty) <=>
    welltyped s /\ welltyped t /\ typeof s = typeof t [sufficient10] by (REWRITE_TAC [term_DISTINCT; term_INJ; type_INJ] THEN MESON_TAC [WELLTYPED; WELLTYPED_LEMMA]);
    (exists dty.
         (exists dty'.
              Equal (typeof s) has_type Fun dty' (Fun dty Bool) /\
              s has_type dty') /\
         t has_type dty) <=>
    welltyped s /\ welltyped t /\ typeof s = typeof t [sufficient9] by GEN_REWRITE_TAC ((o) LAND_CONV (funpow 2 ((o) BINDER_CONV LAND_CONV)))
      [has_type_CASES], sufficient10;
    (exists dty.
         (exists s'.
              Equal (typeof s) = s' /\
              (exists t.
                   s = t /\
                   (exists dty'.
                        s' has_type Fun dty' (Fun dty Bool) /\
                        t has_type dty'))) /\
         t has_type dty) <=>
    welltyped s /\ welltyped t /\ typeof s = typeof t [sufficient8] by REWRITE_TAC [UNWIND_THM1], sufficient9;
    (exists dty.
         (exists s' t dty'.
              (Equal (typeof s) = s' /\ s = t) /\
              s' has_type Fun dty' (Fun dty Bool) /\
              t has_type dty') /\
         t has_type dty) <=>
    welltyped s /\ welltyped t /\ typeof s = typeof t [sufficient7] by REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM], sufficient8;
    (exists dty.
         ((exists n. Comb (Equal (typeof s)) s = Var n (Fun dty Bool)) \/
          (exists ty.
               Comb (Equal (typeof s)) s = Equal ty /\
               Fun dty Bool = Fun ty (Fun ty Bool)) \/
          (exists ty.
               Comb (Equal (typeof s)) s = Select ty /\
               Fun dty Bool = Fun (Fun ty Bool) ty) \/
          (exists s' t dty'.
               Comb (Equal (typeof s)) s = Comb s' t /\
               s' has_type Fun dty' (Fun dty Bool) /\
               t has_type dty') \/
          (exists n dty' t rty.
               Comb (Equal (typeof s)) s = Abs n dty' t /\
               Fun dty Bool = Fun dty' rty /\
               t has_type rty)) /\
         t has_type dty) <=>
    welltyped s /\ welltyped t /\ typeof s = typeof t [sufficient6] by REWRITE_TAC [term_DISTINCT; term_INJ], sufficient7;
  qed by GEN_REWRITE_TAC ((o) ((o) LAND_CONV BINDER_CONV) LAND_CONV) [has_type_CASES], sufficient6;
  forall s t.
      (exists s'.
           Comb (Equal (typeof s)) s = s' /\
           (exists t'.
                t = t' /\
                (exists dty. s' has_type Fun dty Bool /\ t' has_type dty))) <=>
      welltyped s /\ welltyped t /\ typeof s = typeof t [sufficient4] by REWRITE_TAC [UNWIND_THM1], sufficient5;
  forall s t.
      (exists s' t' dty.
           (Comb (Equal (typeof s)) s = s' /\ t = t') /\
           s' has_type Fun dty Bool /\
           t' has_type dty) <=>
      welltyped s /\ welltyped t /\ typeof s = typeof t [sufficient3] by REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM], sufficient4;
  forall s t.
      (exists n. Comb (Comb (Equal (typeof s)) s) t = Var n Bool) \/
      (exists ty.
           Comb (Comb (Equal (typeof s)) s) t = Equal ty /\
           Bool = Fun ty (Fun ty Bool)) \/
      (exists ty.
           Comb (Comb (Equal (typeof s)) s) t = Select ty /\
           Bool = Fun (Fun ty Bool) ty) \/
      (exists s' t' dty.
           Comb (Comb (Equal (typeof s)) s) t = Comb s' t' /\
           s' has_type Fun dty Bool /\
           t' has_type dty) \/
      (exists n dty t' rty.
           Comb (Comb (Equal (typeof s)) s) t = Abs n dty t' /\
           Bool = Fun dty rty /\
           t' has_type rty) <=>
      welltyped s /\ welltyped t /\ typeof s = typeof t [sufficient2] by REWRITE_TAC [term_DISTINCT; term_INJ], sufficient3;
  forall s t.
      Comb (Comb (Equal (typeof s)) s) t has_type Bool <=>
      welltyped s /\ welltyped t /\ typeof s = typeof t [sufficient] by ONCE_REWRITE_TAC [has_type_CASES], sufficient2;
qed by REWRITE_TAC [equation], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Alpha-conversion.                                                         *)
(* ------------------------------------------------------------------------- *)

let ALPHAVARS = define
  `(ALPHAVARS [] tmp <=> (FST tmp = SND tmp)) /\
   (ALPHAVARS (CONS tp oenv) tmp <=>
        (tmp = tp) \/
        ~(FST tp = FST tmp) /\ ~(SND tp = SND tmp) /\ ALPHAVARS oenv tmp)`;;

let RACONV_RULES,RACONV_INDUCT,RACONV_CASES = new_inductive_definition
 `(!env x1 ty1 x2 ty2.
       ALPHAVARS env (Var x1 ty1,Var x2 ty2)
       ==> RACONV env (Var x1 ty1,Var x2 ty2)) /\
  (!env ty. RACONV env (Equal ty,Equal ty)) /\
  (!env ty. RACONV env (Select ty,Select ty)) /\
  (!env s1 t1 s2 t2.
       RACONV env (s1,s2) /\ RACONV env (t1,t2)
       ==> RACONV env (Comb s1 t1,Comb s2 t2)) /\
  (!env x1 ty1 t1 x2 ty2 t2.
       (ty1 = ty2) /\ RACONV (CONS ((Var x1 ty1),(Var x2 ty2)) env) (t1,t2)
       ==> RACONV env (Abs x1 ty1 t1,Abs x2 ty2 t2))`;;

let RACONV = Miz3_inline.prove
 (`(RACONV env (Var x1 ty1,Var x2 ty2) <=>
        ALPHAVARS env (Var x1 ty1,Var x2 ty2)) /\
   (RACONV env (Var x1 ty1,Equal ty2) <=> F) /\
   (RACONV env (Var x1 ty1,Select ty2) <=> F) /\
   (RACONV env (Var x1 ty1,Comb l2 r2) <=> F) /\
   (RACONV env (Var x1 ty1,Abs x2 ty2 t2) <=> F) /\
   (RACONV env (Equal ty1,Var x2 ty2) <=> F) /\
   (RACONV env (Equal ty1,Equal ty2) <=> (ty1 = ty2)) /\
   (RACONV env (Equal ty1,Select ty2) <=> F) /\
   (RACONV env (Equal ty1,Comb l2 r2) <=> F) /\
   (RACONV env (Equal ty1,Abs x2 ty2 t2) <=> F) /\
   (RACONV env (Select ty1,Var x2 ty2) <=> F) /\
   (RACONV env (Select ty1,Equal ty2) <=> F) /\
   (RACONV env (Select ty1,Select ty2) <=> (ty1 = ty2)) /\
   (RACONV env (Select ty1,Comb l2 r2) <=> F) /\
   (RACONV env (Select ty1,Abs x2 ty2 t2) <=> F) /\
   (RACONV env (Comb l1 r1,Var x2 ty2) <=> F) /\
   (RACONV env (Comb l1 r1,Equal ty2) <=> F) /\
   (RACONV env (Comb l1 r1,Select ty2) <=> F) /\
   (RACONV env (Comb l1 r1,Comb l2 r2) <=>
        RACONV env (l1,l2) /\ RACONV env (r1,r2)) /\
   (RACONV env (Comb l1 r1,Abs x2 ty2 t2) <=> F) /\
   (RACONV env (Abs x1 ty1 t1,Var x2 ty2) <=> F) /\
   (RACONV env (Abs x1 ty1 t1,Equal ty2) <=> F) /\
   (RACONV env (Abs x1 ty1 t1,Select ty2) <=> F) /\
   (RACONV env (Abs x1 ty1 t1,Comb l2 r2) <=> F) /\
   (RACONV env (Abs x1 ty1 t1,Abs x2 ty2 t2) <=>
        (ty1 = ty2) /\ RACONV (CONS (Var x1 ty1,Var x2 ty2) env) (t1,t2))`,
  ("@binding:Model/syntax.ml:136:4:RACONV:0", {miz|parameter l1 r1 l2 r2 t1 t2 be term;
parameter x1 x2 be (char)list;
parameter ty1 ty2 be type;
parameter env be (term#term)list;
(RACONV env (Var x1 ty1,Var x2 ty2) <=>
 ALPHAVARS env (Var x1 ty1,Var x2 ty2)) /\
(RACONV env (Var x1 ty1,Equal ty2) <=> false) /\
(RACONV env (Var x1 ty1,Select ty2) <=> false) /\
(RACONV env (Var x1 ty1,Comb l2 r2) <=> false) /\
(RACONV env (Var x1 ty1,Abs x2 ty2 t2) <=> false) /\
(RACONV env (Equal ty1,Var x2 ty2) <=> false) /\
(RACONV env (Equal ty1,Equal ty2) <=> ty1 = ty2) /\
(RACONV env (Equal ty1,Select ty2) <=> false) /\
(RACONV env (Equal ty1,Comb l2 r2) <=> false) /\
(RACONV env (Equal ty1,Abs x2 ty2 t2) <=> false) /\
(RACONV env (Select ty1,Var x2 ty2) <=> false) /\
(RACONV env (Select ty1,Equal ty2) <=> false) /\
(RACONV env (Select ty1,Select ty2) <=> ty1 = ty2) /\
(RACONV env (Select ty1,Comb l2 r2) <=> false) /\
(RACONV env (Select ty1,Abs x2 ty2 t2) <=> false) /\
(RACONV env (Comb l1 r1,Var x2 ty2) <=> false) /\
(RACONV env (Comb l1 r1,Equal ty2) <=> false) /\
(RACONV env (Comb l1 r1,Select ty2) <=> false) /\
(RACONV env (Comb l1 r1,Comb l2 r2) <=>
 RACONV env (l1,l2) /\ RACONV env (r1,r2)) /\
(RACONV env (Comb l1 r1,Abs x2 ty2 t2) <=> false) /\
(RACONV env (Abs x1 ty1 t1,Var x2 ty2) <=> false) /\
(RACONV env (Abs x1 ty1 t1,Equal ty2) <=> false) /\
(RACONV env (Abs x1 ty1 t1,Select ty2) <=> false) /\
(RACONV env (Abs x1 ty1 t1,Comb l2 r2) <=> false) /\
(RACONV env (Abs x1 ty1 t1,Abs x2 ty2 t2) <=>
 ty1 = ty2 /\ RACONV (CONS (Var x1 ty1,Var x2 ty2) env) (t1,t2))
proof
  RACONV env (Var x1 ty1,Var x2 ty2) <=>
  ALPHAVARS env (Var x1 ty1,Var x2 ty2) [branch]
  proof
    (exists x1' ty1' x2' ty2'.
         Var x1 ty1,Var x2 ty2 = Var x1' ty1',Var x2' ty2' /\
         ALPHAVARS env (Var x1' ty1',Var x2' ty2')) \/
    (exists ty. Var x1 ty1,Var x2 ty2 = Equal ty,Equal ty) \/
    (exists ty. Var x1 ty1,Var x2 ty2 = Select ty,Select ty) \/
    (exists s1 t1 s2 t2.
         Var x1 ty1,Var x2 ty2 = Comb s1 t1,Comb s2 t2 /\
         RACONV env (s1,s2) /\
         RACONV env (t1,t2)) \/
    (exists x1' ty1' t1 x2' ty2' t2.
         Var x1 ty1,Var x2 ty2 = Abs x1' ty1' t1,Abs x2' ty2' t2 /\
         ty1' = ty2' /\
         RACONV (CONS (Var x1' ty1',Var x2' ty2') env) (t1,t2)) <=>
    ALPHAVARS env (Var x1 ty1,Var x2 ty2) [sufficient] by (REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ] THEN MESON_TAC []);
  qed by GEN_REWRITE_TAC LAND_CONV [RACONV_CASES], sufficient;
  RACONV env (Var x1 ty1,Equal ty2) <=> false [branch2] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Var x1 ty1,Select ty2) <=> false [branch3] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Var x1 ty1,Comb l2 r2) <=> false [branch4] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Var x1 ty1,Abs x2 ty2 t2) <=> false [branch5] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Equal ty1,Var x2 ty2) <=> false [branch6] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Equal ty1,Equal ty2) <=> ty1 = ty2 [branch7]
  proof
    (exists ty. ty1 = ty /\ ty2 = ty) <=> ty1 = ty2 [sufficient3] by MESON_TAC [];
    (exists x1 ty1' x2 ty2'.
         Equal ty1,Equal ty2 = Var x1 ty1',Var x2 ty2' /\
         ALPHAVARS env (Var x1 ty1',Var x2 ty2')) \/
    (exists ty. Equal ty1,Equal ty2 = Equal ty,Equal ty) \/
    (exists ty. Equal ty1,Equal ty2 = Select ty,Select ty) \/
    (exists s1 t1 s2 t2.
         Equal ty1,Equal ty2 = Comb s1 t1,Comb s2 t2 /\
         RACONV env (s1,s2) /\
         RACONV env (t1,t2)) \/
    (exists x1 ty1' t1 x2 ty2' t2.
         Equal ty1,Equal ty2 = Abs x1 ty1' t1,Abs x2 ty2' t2 /\
         ty1' = ty2' /\
         RACONV (CONS (Var x1 ty1',Var x2 ty2') env) (t1,t2)) <=>
    ty1 = ty2 [sufficient2] by REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ], sufficient3;
  qed by GEN_REWRITE_TAC LAND_CONV [RACONV_CASES], sufficient2;
  RACONV env (Equal ty1,Select ty2) <=> false [branch8] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Equal ty1,Comb l2 r2) <=> false [branch9] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Equal ty1,Abs x2 ty2 t2) <=> false [branch10] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Select ty1,Var x2 ty2) <=> false [branch11] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Select ty1,Equal ty2) <=> false [branch12] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Select ty1,Select ty2) <=> ty1 = ty2 [branch13]
  proof
    (exists ty. ty1 = ty /\ ty2 = ty) <=> ty1 = ty2 [sufficient5] by MESON_TAC [];
    (exists x1 ty1' x2 ty2'.
         Select ty1,Select ty2 = Var x1 ty1',Var x2 ty2' /\
         ALPHAVARS env (Var x1 ty1',Var x2 ty2')) \/
    (exists ty. Select ty1,Select ty2 = Equal ty,Equal ty) \/
    (exists ty. Select ty1,Select ty2 = Select ty,Select ty) \/
    (exists s1 t1 s2 t2.
         Select ty1,Select ty2 = Comb s1 t1,Comb s2 t2 /\
         RACONV env (s1,s2) /\
         RACONV env (t1,t2)) \/
    (exists x1 ty1' t1 x2 ty2' t2.
         Select ty1,Select ty2 = Abs x1 ty1' t1,Abs x2 ty2' t2 /\
         ty1' = ty2' /\
         RACONV (CONS (Var x1 ty1',Var x2 ty2') env) (t1,t2)) <=>
    ty1 = ty2 [sufficient4] by REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ], sufficient5;
  qed by GEN_REWRITE_TAC LAND_CONV [RACONV_CASES], sufficient4;
  RACONV env (Select ty1,Comb l2 r2) <=> false [branch14] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Select ty1,Abs x2 ty2 t2) <=> false [branch15] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Comb l1 r1,Var x2 ty2) <=> false [branch16] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Comb l1 r1,Equal ty2) <=> false [branch17] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Comb l1 r1,Select ty2) <=> false [branch18] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Comb l1 r1,Comb l2 r2) <=>
  RACONV env (l1,l2) /\ RACONV env (r1,r2) [branch19]
  proof
    (exists x1 ty1 x2 ty2.
         Comb l1 r1,Comb l2 r2 = Var x1 ty1,Var x2 ty2 /\
         ALPHAVARS env (Var x1 ty1,Var x2 ty2)) \/
    (exists ty. Comb l1 r1,Comb l2 r2 = Equal ty,Equal ty) \/
    (exists ty. Comb l1 r1,Comb l2 r2 = Select ty,Select ty) \/
    (exists s1 t1 s2 t2.
         Comb l1 r1,Comb l2 r2 = Comb s1 t1,Comb s2 t2 /\
         RACONV env (s1,s2) /\
         RACONV env (t1,t2)) \/
    (exists x1 ty1 t1 x2 ty2 t2.
         Comb l1 r1,Comb l2 r2 = Abs x1 ty1 t1,Abs x2 ty2 t2 /\
         ty1 = ty2 /\
         RACONV (CONS (Var x1 ty1,Var x2 ty2) env) (t1,t2)) <=>
    RACONV env (l1,l2) /\ RACONV env (r1,r2) [sufficient6] by (REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ] THEN MESON_TAC []);
  qed by GEN_REWRITE_TAC LAND_CONV [RACONV_CASES], sufficient6;
  RACONV env (Comb l1 r1,Abs x2 ty2 t2) <=> false [branch20] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Abs x1 ty1 t1,Var x2 ty2) <=> false [branch21] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Abs x1 ty1 t1,Equal ty2) <=> false [branch22] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Abs x1 ty1 t1,Select ty2) <=> false [branch23] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Abs x1 ty1 t1,Comb l2 r2) <=> false [branch24] by (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES] THEN REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]);
  RACONV env (Abs x1 ty1 t1,Abs x2 ty2 t2) <=>
  ty1 = ty2 /\ RACONV (CONS (Var x1 ty1,Var x2 ty2) env) (t1,t2) [branch25]
  proof
    (exists x1' ty1' x2' ty2'.
         Abs x1 ty1 t1,Abs x2 ty2 t2 = Var x1' ty1',Var x2' ty2' /\
         ALPHAVARS env (Var x1' ty1',Var x2' ty2')) \/
    (exists ty. Abs x1 ty1 t1,Abs x2 ty2 t2 = Equal ty,Equal ty) \/
    (exists ty. Abs x1 ty1 t1,Abs x2 ty2 t2 = Select ty,Select ty) \/
    (exists s1 t1' s2 t2'.
         Abs x1 ty1 t1,Abs x2 ty2 t2 = Comb s1 t1',Comb s2 t2' /\
         RACONV env (s1,s2) /\
         RACONV env (t1',t2')) \/
    (exists x1' ty1' t1' x2' ty2' t2'.
         Abs x1 ty1 t1,Abs x2 ty2 t2 = Abs x1' ty1' t1',Abs x2' ty2' t2' /\
         ty1' = ty2' /\
         RACONV (CONS (Var x1' ty1',Var x2' ty2') env) (t1',t2')) <=>
    ty1 = ty2 /\ RACONV (CONS (Var x1 ty1,Var x2 ty2) env) (t1,t2) [sufficient7] by (REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ] THEN MESON_TAC []);
  qed by GEN_REWRITE_TAC LAND_CONV [RACONV_CASES], sufficient7;
qed by REPEAT CONJ_TAC, branch, branch2, branch3, branch4, branch5, branch6, branch7, branch8, branch9, branch10, branch11, branch12, branch13, branch14, branch15, branch16, branch17, branch18, branch19, branch20, branch21, branch22, branch23, branch24, branch25;
|miz}));;

let ACONV = new_definition
 `ACONV t1 t2 <=> RACONV [] (t1,t2)`;;

(* ------------------------------------------------------------------------- *)
(* Reflexivity.                                                              *)
(* ------------------------------------------------------------------------- *)

let ALPHAVARS_REFL = Miz3_inline.prove
 (`!env t. ALL (\(s,t). s = t) env ==> ALPHAVARS env (t,t)`,
  ("@binding:Model/syntax.ml:176:4:ALPHAVARS_REFL:0", {miz|!(env:(?174384#?174384)list) t. (ALL (\(s,t). s = t) env ==> ALPHAVARS env (t,t))
proof
  forall p1 p2 a1.
      (forall t.
           ALL (\((s :?174384),t). (s :?174384) = t) a1
           ==> ALPHAVARS a1 (t,t))
      ==> (forall t.
               p1 = p2 /\ ALL (\((s :?174384),t). (s :?174384) = t) a1
               ==> t,t = p1,p2 \/
                   ~(p1 = t) /\ ~(p2 = t) /\ ALPHAVARS a1 (t,t)) [sufficient3] by MESON_TAC [PAIR_EQ];
  forall a0 a1.
      (forall t.
           ALL (\((s :?174384),t). (s :?174384) = t) a1
           ==> ALPHAVARS a1 (t,t))
      ==> (forall t.
               (\((s :?174384),t). (s :?174384) = t) a0 /\
               ALL (\((s :?174384),t). (s :?174384) = t) a1
               ==> t,t = a0 \/
                   ~(FST a0 = t) /\ ~(SND a0 = t) /\ ALPHAVARS a1 (t,t)) [sufficient2] by REWRITE_TAC [FORALL_PAIR_THM], sufficient3;
  (forall (t :?174384).
       ALL (\(s,(t :?174384)). s = (t :?174384)) []
       ==> ALPHAVARS [] ((t :?174384),(t :?174384))) /\
  (forall a0 a1.
       (forall (t :?174384).
            ALL (\(s,(t :?174384)). s = (t :?174384)) a1
            ==> ALPHAVARS a1 ((t :?174384),(t :?174384)))
       ==> (forall (t :?174384).
                ALL (\(s,(t :?174384)). s = (t :?174384)) (CONS a0 a1)
                ==> ALPHAVARS (CONS a0 a1) ((t :?174384),(t :?174384)))) [sufficient] by REWRITE_TAC [ALL; ALPHAVARS], sufficient2;
qed by MATCH_MP_TAC list_INDUCT, sufficient;
|miz}));;

let RACONV_REFL = Miz3_inline.prove
 (`!t env. ALL (\(s,t). s = t) env ==> RACONV env (t,t)`,
  ("@binding:Model/syntax.ml:182:4:RACONV_REFL:0", {miz|forall t env. ALL (\(s,t). s = t) env ==> RACONV env (t,t)
proof
  now [branch]
    let env be (term#term)list;
    let a0 be (char)list;
    let a1 be type;
    assume ALL (\(s,t). s = t) env [hyp];
    thus ALPHAVARS env (Var a0 a1,Var a0 a1) by ASM_SIMP_TAC [ALPHAVARS_REFL], hyp;
  end;
  now [branch2]
    let a1 a0 be term;
    let env be (term#term)list;
    assume forall env. ALL (\(s,t). s = t) env ==> RACONV env (a0,a0) [hyp2];
    assume forall env. ALL (\(s,t). s = t) env ==> RACONV env (a1,a1) [hyp3];
    assume ALL (\(s,t). s = t) env [hyp4];
    thus RACONV env (a0,a0) by ASM_MESON_TAC [], hyp2, hyp3, hyp4;
  end;
  now [branch3]
    let a0 a1 be term;
    let env be (term#term)list;
    assume forall env. ALL (\(s,t). s = t) env ==> RACONV env (a0,a0) [hyp5];
    assume forall env. ALL (\(s,t). s = t) env ==> RACONV env (a1,a1) [hyp6];
    assume ALL (\(s,t). s = t) env [hyp7];
    thus RACONV env (a1,a1) by ASM_MESON_TAC [], hyp5, hyp6, hyp7;
  end;
  now [branch4]
    let a0 be (char)list;
    let a1 be type;
    let env be (term#term)list;
    let a2 be term;
    assume forall env. ALL (\(s,t). s = t) env ==> RACONV env (a2,a2) [hyp8];
    assume ALL (\(s,t). s = t) env [hyp9];
    thus RACONV (CONS (Var a0 a1,Var a0 a1) env) (a2,a2)
    proof
      ALL (\(s,t). s = t) (CONS (Var a0 a1,Var a0 a1) env) [sufficient3] by ASM_REWRITE_TAC [ALL], hyp9;
    qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp8, hyp9, sufficient3;
  end;
  (forall a0 a1 env.
       ALL (\(s,t). s = t) env ==> ALPHAVARS env (Var a0 a1,Var a0 a1)) /\
  (forall a0 a1.
       (forall env. ALL (\(s,t). s = t) env ==> RACONV env (a0,a0)) /\
       (forall env. ALL (\(s,t). s = t) env ==> RACONV env (a1,a1))
       ==> (forall env.
                ALL (\(s,t). s = t) env
                ==> RACONV env (a0,a0) /\ RACONV env (a1,a1))) /\
  (forall a0 a1 a2.
       (forall env. ALL (\(s,t). s = t) env ==> RACONV env (a2,a2))
       ==> (forall env.
                ALL (\(s,t). s = t) env
                ==> RACONV (CONS (Var a0 a1,Var a0 a1) env) (a2,a2))) [sufficient2] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4;
  (forall a0 a1 env.
       ALL (\(s,t). s = t) env ==> RACONV env (Var a0 a1,Var a0 a1)) /\
  (forall a env.
       ALL (\(s,t). s = t) env ==> RACONV env (Equal a,Equal a)) /\
  (forall a env.
       ALL (\(s,t). s = t) env ==> RACONV env (Select a,Select a)) /\
  (forall a0 a1.
       (forall env. ALL (\(s,t). s = t) env ==> RACONV env (a0,a0)) /\
       (forall env. ALL (\(s,t). s = t) env ==> RACONV env (a1,a1))
       ==> (forall env.
                ALL (\(s,t). s = t) env
                ==> RACONV env (Comb a0 a1,Comb a0 a1))) /\
  (forall a0 a1 a2.
       (forall env. ALL (\(s,t). s = t) env ==> RACONV env (a2,a2))
       ==> (forall env.
                ALL (\(s,t). s = t) env
                ==> RACONV env (Abs a0 a1 a2,Abs a0 a1 a2))) [sufficient] by REWRITE_TAC [RACONV], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let ACONV_REFL = Miz3_inline.prove
 (`!t. ACONV t t`,
  ("@binding:Model/syntax.ml:192:4:ACONV_REFL:0", {miz|!(t:term). (ACONV:term->term->bool) (t:term) (t:term) [1]
proof
  !(t:term).
      (RACONV:(term#term)list->term#term->bool) [] ((t:term),(t:term)) [2]
    by SIMP_TAC [RACONV_REFL; ALL];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ACONV]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Alpha-convertible terms have the same type (if welltyped).                *)
(* ------------------------------------------------------------------------- *)

let ALPHAVARS_TYPE = Miz3_inline.prove
 (`!env s t. ALPHAVARS env (s,t) /\
             ALL (\(x,y). welltyped x /\ welltyped y /\
                          (typeof x = typeof y)) env /\
             welltyped s /\ welltyped t
           ==> (typeof s = typeof t)`,
  ("@binding:Model/syntax.ml:200:4:ALPHAVARS_TYPE:0", {miz|forall env s t.
    ALPHAVARS env (s,t) /\
    ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y) env /\
    welltyped s /\
    welltyped t
    ==> typeof s = typeof t
proof
  (forall s t.
       s = t /\ welltyped s /\ welltyped t ==> typeof s = typeof t) /\
  (forall p1 p2 a1.
       (forall s t.
            ALPHAVARS a1 (s,t) /\
            ALL
            (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
            a1 /\
            welltyped s /\
            welltyped t
            ==> typeof s = typeof t)
       ==> (forall s t.
                (s = p1 /\ t = p2 \/
                 ~(p1 = s) /\ ~(p2 = t) /\ ALPHAVARS a1 (s,t)) /\
                ((welltyped p1 /\ welltyped p2 /\ typeof p1 = typeof p2) /\
                 ALL
                 (\(x,y).
                      welltyped x /\ welltyped y /\ typeof x = typeof y)
                 a1) /\
                welltyped s /\
                welltyped t
                ==> typeof s = typeof t)) [sufficient2]
  proof
    thus forall s t. s = t /\ welltyped s /\ welltyped t ==> typeof s = typeof t by SIMP_TAC [];
    thus forall p1 p2 a1.
        (forall s t.
             ALPHAVARS a1 (s,t) /\
             ALL
             (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
             a1 /\
             welltyped s /\
             welltyped t
             ==> typeof s = typeof t)
        ==> (forall s t.
                 (s = p1 /\ t = p2 \/
                  ~(p1 = s) /\ ~(p2 = t) /\ ALPHAVARS a1 (s,t)) /\
                 ((welltyped p1 /\ welltyped p2 /\ typeof p1 = typeof p2) /\
                  ALL
                  (\(x,y).
                       welltyped x /\ welltyped y /\ typeof x = typeof y)
                  a1) /\
                 welltyped s /\
                 welltyped t
                 ==> typeof s = typeof t)
    proof
      now [first]
        let p2 p1 s t be term;
        let a1 be (term#term)list;
        assume forall s t.
            ALPHAVARS a1 (s,t) /\
            ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y) a1 /\
            welltyped s /\
            welltyped t
            ==> typeof s = typeof t [hyp];
        assume s = p1 [hyp2];
        assume t = p2 [hyp3];
        assume welltyped p1 [hyp4];
        assume welltyped p2 [hyp5];
        assume typeof p1 = typeof p2 [hyp6];
        assume ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y) a1 [hyp7];
        assume welltyped s [hyp8];
        assume welltyped t [hyp9];
        thus typeof s = typeof t by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
      end;
      now [second]
        let p2 p1 s t be term;
        let a1 be (term#term)list;
        assume forall s t.
            ALPHAVARS a1 (s,t) /\
            ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y) a1 /\
            welltyped s /\
            welltyped t
            ==> typeof s = typeof t [hyp10];
        assume ~(p1 = s) [hyp11];
        assume ~(p2 = t) [hyp12];
        assume ALPHAVARS a1 (s,t) [hyp13];
        assume welltyped p1 [hyp14];
        assume welltyped p2 [hyp15];
        assume typeof p1 = typeof p2 [hyp16];
        assume ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y) a1 [hyp17];
        assume welltyped s [hyp18];
        assume welltyped t [hyp19];
        thus typeof s = typeof t by ASM_MESON_TAC [], hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19;
      end;
    qed by REPEAT STRIP_TAC, first, second;
  end;
  (forall s t.
       ALPHAVARS [] (s,t) /\
       ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y) [] /\
       welltyped s /\
       welltyped t
       ==> typeof s = typeof t) /\
  (forall a0 a1.
       (forall s t.
            ALPHAVARS a1 (s,t) /\
            ALL
            (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
            a1 /\
            welltyped s /\
            welltyped t
            ==> typeof s = typeof t)
       ==> (forall s t.
                ALPHAVARS (CONS a0 a1) (s,t) /\
                ALL
                (\(x,y).
                     welltyped x /\ welltyped y /\ typeof x = typeof y)
                (CONS a0 a1) /\
                welltyped s /\
                welltyped t
                ==> typeof s = typeof t)) [sufficient] by REWRITE_TAC [FORALL_PAIR_THM; ALPHAVARS; ALL; PAIR_EQ], sufficient2;
qed by MATCH_MP_TAC list_INDUCT, sufficient;
|miz}));;

let RACONV_TYPE = Miz3_inline.prove
 (`!env p. RACONV env p
           ==> ALL (\(x,y). welltyped x /\ welltyped y /\
                        (typeof x = typeof y)) env /\
               welltyped (FST p) /\ welltyped (SND p)
               ==> (typeof (FST p) = typeof (SND p))`,
  ("@binding:Model/syntax.ml:212:4:RACONV_TYPE:0", {miz|!env p. (RACONV env p
==> ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y) env /\
    welltyped (FST p) /\
    welltyped (SND p)
==> typeof (FST p) = typeof (SND p))
proof
  now [branch]
    let env be (term#term)list;
    let x1 x2 be (char)list;
    let ty1 ty2 be type;
    assume ALPHAVARS env (Var x1 ty1,Var x2 ty2) [hyp];
    assume ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y) env [hyp2];
    assume welltyped (Var x1 ty1) [hyp3];
    assume welltyped (Var x2 ty2) [hyp4];
    thus ty1 = ty2 by ASM_MESON_TAC [typeof; ALPHAVARS_TYPE], hyp, hyp2, hyp3, hyp4;
  end;
  now [branch2]
    let t1 t2 s1 s2 be term;
    let env be (term#term)list;
    assume ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y) env /\
    welltyped s1 /\
    welltyped s2
    ==> typeof s1 = typeof s2 [hyp5];
    assume ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y) env /\
    welltyped t1 /\
    welltyped t2
    ==> typeof t1 = typeof t2 [hyp6];
    assume ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y) env [hyp7];
    assume welltyped (Comb s1 t1) [hyp8];
    assume welltyped (Comb s2 t2) [hyp9];
    thus codomain (typeof s1) = codomain (typeof s2)
    proof
      ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y) env /\
      welltyped s1 /\
      welltyped s2 [sufficient4] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [WELLTYPED_CLAUSES]), hyp6, hyp7, hyp8, hyp9;
      typeof s1 = typeof s2 [sufficient3] by FIRST_X_ASSUM MATCH_MP_TAC, hyp5, hyp6, hyp7, hyp8, hyp9, sufficient4;
    qed by AP_TERM_TAC, sufficient3;
  end;
  now [branch3]
    let x1 x2 be (char)list;
    let env be (term#term)list;
    let ty1 ty2 be type;
    let t1 t2 be term;
    assume ty1 = ty2 [hyp10];
    assume ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
    (CONS (Var x1 ty1,Var x2 ty2) env) /\
    welltyped t1 /\
    welltyped t2
    ==> typeof t1 = typeof t2 [hyp11];
    assume ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y) env [hyp12];
    assume welltyped (Abs x1 ty1 t1) [hyp13];
    assume welltyped (Abs x2 ty2 t2) [hyp14];
    thus Fun ty1 (typeof t1) = Fun ty2 (typeof t2)
    proof
      (welltyped (Var x1 ty2) /\
       welltyped (Var x2 ty2) /\
       typeof (Var x1 ty2) = typeof (Var x2 ty2)) /\
      welltyped t1 /\
      welltyped t2 [sufficient8] by (REWRITE_TAC [typeof] THEN ASM_MESON_TAC [WELLTYPED_CLAUSES]), hyp10, hyp12, hyp13, hyp14;
      ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
      (CONS (Var x1 ty1,Var x2 ty2) env) /\
      welltyped t1 /\
      welltyped t2 [sufficient7] by ASM_REWRITE_TAC [ALL], hyp10, hyp12, hyp13, hyp14, sufficient8;
      typeof t1 = typeof t2 [sufficient6] by FIRST_X_ASSUM MATCH_MP_TAC, hyp10, hyp11, hyp12, hyp13, hyp14, sufficient7;
      Fun ty2 (typeof t1) = Fun ty2 (typeof t2) [sufficient5] by AP_TERM_TAC, sufficient6;
    qed by ASM_REWRITE_TAC [], hyp10, hyp11, hyp12, hyp13, hyp14, sufficient5;
  end;
  (forall env x1 ty1 x2 ty2.
       ALPHAVARS env (Var x1 ty1,Var x2 ty2)
       ==> ALL
           (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
           env /\
           welltyped (Var x1 ty1) /\
           welltyped (Var x2 ty2)
       ==> ty1 = ty2) /\
  (forall env s1 t1 s2 t2.
       (ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
        env /\
        welltyped s1 /\
        welltyped s2
        ==> typeof s1 = typeof s2) /\
       (ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
        env /\
        welltyped t1 /\
        welltyped t2
        ==> typeof t1 = typeof t2)
       ==> ALL
           (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
           env /\
           welltyped (Comb s1 t1) /\
           welltyped (Comb s2 t2)
       ==> codomain (typeof s1) = codomain (typeof s2)) /\
  (forall env x1 ty1 t1 x2 ty2 t2.
       ty1 = ty2 /\
       (ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
        (CONS (Var x1 ty1,Var x2 ty2) env) /\
        welltyped t1 /\
        welltyped t2
        ==> typeof t1 = typeof t2)
       ==> ALL
           (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
           env /\
           welltyped (Abs x1 ty1 t1) /\
           welltyped (Abs x2 ty2 t2)
       ==> Fun ty1 (typeof t1) = Fun ty2 (typeof t2)) [sufficient2] by REPEAT STRIP_TAC, branch, branch2, branch3;
  (forall env x1 ty1 x2 ty2.
       ALPHAVARS env (Var x1 ty1,Var x2 ty2)
       ==> ALL
           (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
           env /\
           welltyped (FST (Var x1 ty1,Var x2 ty2)) /\
           welltyped (SND (Var x1 ty1,Var x2 ty2))
       ==> typeof (FST (Var x1 ty1,Var x2 ty2)) =
           typeof (SND (Var x1 ty1,Var x2 ty2))) /\
  (forall env ty.
       ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
       env /\
       welltyped (FST (Equal ty,Equal ty)) /\
       welltyped (SND (Equal ty,Equal ty))
       ==> typeof (FST (Equal ty,Equal ty)) =
           typeof (SND (Equal ty,Equal ty))) /\
  (forall env ty.
       ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
       env /\
       welltyped (FST (Select ty,Select ty)) /\
       welltyped (SND (Select ty,Select ty))
       ==> typeof (FST (Select ty,Select ty)) =
           typeof (SND (Select ty,Select ty))) /\
  (forall env s1 t1 s2 t2.
       (ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
        env /\
        welltyped (FST (s1,s2)) /\
        welltyped (SND (s1,s2))
        ==> typeof (FST (s1,s2)) = typeof (SND (s1,s2))) /\
       (ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
        env /\
        welltyped (FST (t1,t2)) /\
        welltyped (SND (t1,t2))
        ==> typeof (FST (t1,t2)) = typeof (SND (t1,t2)))
       ==> ALL
           (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
           env /\
           welltyped (FST (Comb s1 t1,Comb s2 t2)) /\
           welltyped (SND (Comb s1 t1,Comb s2 t2))
       ==> typeof (FST (Comb s1 t1,Comb s2 t2)) =
           typeof (SND (Comb s1 t1,Comb s2 t2))) /\
  (forall env x1 ty1 t1 x2 ty2 t2.
       ty1 = ty2 /\
       (ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
        (CONS (Var x1 ty1,Var x2 ty2) env) /\
        welltyped (FST (t1,t2)) /\
        welltyped (SND (t1,t2))
        ==> typeof (FST (t1,t2)) = typeof (SND (t1,t2)))
       ==> ALL
           (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y)
           env /\
           welltyped (FST (Abs x1 ty1 t1,Abs x2 ty2 t2)) /\
           welltyped (SND (Abs x1 ty1 t1,Abs x2 ty2 t2))
       ==> typeof (FST (Abs x1 ty1 t1,Abs x2 ty2 t2)) =
           typeof (SND (Abs x1 ty1 t1,Abs x2 ty2 t2))) [sufficient] by REWRITE_TAC [FORALL_PAIR_THM; typeof], sufficient2;
qed by MATCH_MP_TAC RACONV_INDUCT, sufficient;
|miz}));;

let ACONV_TYPE = Miz3_inline.prove
 (`!s t. ACONV s t ==> welltyped s /\ welltyped t ==> (typeof s = typeof t)`,
  ("@binding:Model/syntax.ml:228:4:ACONV_TYPE:0", {miz|forall s t.
    ACONV s t ==> welltyped s /\ welltyped t ==> typeof s = typeof t
proof
  let s t be term;
qed by (MP_TAC
  (SPECL [`[]:(term#term)list`; `(s:term,t:term)`]
     RACONV_TYPE) THEN REWRITE_TAC [ACONV; ALL]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* HOL version of "term_union".                                              *)
(* ------------------------------------------------------------------------- *)

let TERM_UNION = define
 `(TERM_UNION [] l2 = l2) /\
  (TERM_UNION (CONS h t) l2 =
        let subun = TERM_UNION t l2 in
        if EX (ACONV h) subun then subun else CONS h subun)`;;

let TERM_UNION_NONEW = Miz3_inline.prove
 (`!l1 l2 x. MEM x (TERM_UNION l1 l2) ==> MEM x l1 \/ MEM x l2`,
  ("@binding:Model/syntax.ml:244:4:TERM_UNION_NONEW:0", {miz|!l1 l2 x. MEM x (TERM_UNION l1 l2) ==> MEM x l1 \/ MEM x l2 [1]
proof
  !l2 x. MEM x (TERM_UNION [] l2) ==> MEM x [] \/ MEM x l2 [2]
    by REWRITE_TAC [TERM_UNION; MEM];
  !h t.
      (!l2 x. MEM x (TERM_UNION t l2) ==> MEM x t \/ MEM x l2)
      ==> (!l2 x.
               MEM x (TERM_UNION (CONS h t) l2)
               ==> MEM x (CONS h t) \/ MEM x l2) [3]
  proof
    let h be term;
    let t be (term)list;
    assume !l2 x. MEM x (TERM_UNION t l2) ==> MEM x t \/ MEM x l2 [4];
    !l2 subun.
    TERM_UNION t l2 = subun
    ==> (!l2 x.
       MEM x
       (if EX (ACONV h) (TERM_UNION t l2)
        then TERM_UNION t l2
        else CONS h (TERM_UNION t l2))
       ==> (x = h \/ MEM x t) \/ MEM x l2) [5]
    proof
      let l2 subun be (term)list;
      assume TERM_UNION t l2 = subun [6];
      !x l2'.
          MEM x
          (if EX (ACONV h) (TERM_UNION t l2')
           then TERM_UNION t l2'
           else CONS h (TERM_UNION t l2'))
          ==> (x = h \/ MEM x t) \/ MEM x l2' [7]
      proof
        let x be term;
        let l2' be (term)list;
        EX (ACONV h) (TERM_UNION t l2')
        ==> MEM x (TERM_UNION t l2')
        ==> (x = h \/ MEM x t) \/ MEM x l2' [8]
        proof
          assume EX (ACONV h) (TERM_UNION t l2') [9];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ACONV_REFL]),4,6,9;
        ~EX (ACONV h) (TERM_UNION t l2')
        ==> MEM x (CONS h (TERM_UNION t l2'))
        ==> (x = h \/ MEM x t) \/ MEM x l2' [10]
        proof
          assume ~EX (ACONV h) (TERM_UNION t l2') [11];
          x = h \/ MEM x (TERM_UNION t l2')
          ==> (x = h \/ MEM x t) \/ MEM x l2' [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ACONV_REFL]),4,6,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MEM]),4,6,11,12;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,6,8,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT GEN_TAC),4,6,7;
    !l2 x.
    MEM x
    (let subun = TERM_UNION t l2 in
    if EX (ACONV h) subun then subun else CONS h subun)
    ==> (x = h \/ MEM x t) \/ MEM x l2 [13]
      by MIZ3_HOL_BRANCHES [""] 1 (LET_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TERM_UNION; MEM]),4,13;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let TERM_UNION_THM = Miz3_inline.prove
 (`!l1 l2 x. MEM x l1 \/ MEM x l2
             ==> ?y. MEM y (TERM_UNION l1 l2) /\ ACONV x y`,
  ("@binding:Model/syntax.ml:250:4:TERM_UNION_THM:0", {miz|!l1 l2 x.
    MEM x l1 \/ MEM x l2
    ==> (?y. MEM y (TERM_UNION l1 l2) /\ ACONV x y) [1]
proof
  !l2 x. MEM x l2 ==> (?y. MEM y l2 /\ ACONV x y) [2]
    by MESON_TAC [ACONV_REFL];
  !l2 x.
      MEM x [] \/ MEM x l2
      ==> (?y. MEM y (TERM_UNION [] l2) /\ ACONV x y) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TERM_UNION; MEM; GSYM EX_MEM]),2;
  !h t.
      (!l2 x.
           MEM x t \/ MEM x l2
           ==> (?y. MEM y (TERM_UNION t l2) /\ ACONV x y))
      ==> (!l2 x.
               MEM x (CONS h t) \/ MEM x l2
               ==> (?y. MEM y (TERM_UNION (CONS h t) l2) /\ ACONV x y)) [4]
  proof
    let h be term;
    let t be (term)list;
    assume !l2 x.
               MEM x t \/ MEM x l2
               ==> (?y. MEM y (TERM_UNION t l2) /\ ACONV x y) [5];
    !l2 x.
    (x = h \/ MEM x t) \/ MEM x l2
    ==> (?y.
       MEM y
       (let subun = TERM_UNION t l2 in
        if ?x. ACONV h x /\ MEM x subun then subun else CONS h subun) /\
       ACONV x y) [6]
    proof
      let l2 be (term)list;
      let x be term;
      !subun.
          TERM_UNION t l2 = subun
          ==> (x = h \/ MEM x t) \/ MEM x l2
          ==> (?y.
                   MEM y
                   (if ?x. ACONV h x /\ MEM x subun
                    then subun
                    else CONS h subun) /\
                   ACONV x y) [7]
      proof
        let subun be (term)list;
        assume TERM_UNION t l2 = subun [8];
        (?x. ACONV h x /\ MEM x subun)
        ==> (x = h \/ MEM x t) \/ MEM x l2
        ==> (?y. MEM y subun /\ ACONV x y) [9]
        proof
          assume ?x. ACONV h x /\ MEM x subun [10];
          x = h ==> (?y. MEM y subun /\ ACONV x y) [11]
          proof
            assume x = h [12];
            ?y. MEM y subun /\ ACONV h y [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ACONV_REFL]),5,8,10,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MEM]),5,8,10,12,13;
          MEM x t ==> (?y. MEM y subun /\ ACONV x y) [14]
          proof
            assume MEM x t [15];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ACONV_REFL]),5,8,10,15;
          MEM x l2 ==> (?y. MEM y subun /\ ACONV x y) [16]
          proof
            assume MEM x l2 [17];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ACONV_REFL]),5,8,10,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (STRIP_TAC),5,8,10,11,14,16;
        ~(?x. ACONV h x /\ MEM x subun)
        ==> (x = h \/ MEM x t) \/ MEM x l2
        ==> (?y. MEM y (CONS h subun) /\ ACONV x y) [18]
        proof
          assume ~(?x. ACONV h x /\ MEM x subun) [19];
          x = h ==> (?y. MEM y (CONS h subun) /\ ACONV x y) [20]
          proof
            assume x = h [21];
            ?y. (y = h \/ MEM y subun) /\ ACONV h y [22]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ACONV_REFL]),5,8,19,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MEM]),5,8,19,21,22;
          MEM x t ==> (?y. MEM y (CONS h subun) /\ ACONV x y) [23]
          proof
            assume MEM x t [24];
            ?y. (y = h \/ MEM y subun) /\ ACONV x y [25]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ACONV_REFL]),5,8,19,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MEM]),5,8,19,24,25;
          MEM x l2 ==> (?y. MEM y (CONS h subun) /\ ACONV x y) [26]
          proof
            assume MEM x l2 [27];
            ?y. (y = h \/ MEM y subun) /\ ACONV x y [28]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ACONV_REFL]),5,8,19,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MEM]),5,8,19,27,28;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (STRIP_TAC),5,8,19,20,23,26;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),5,8,9,18;
    qed by MIZ3_HOL_BRANCHES [""] 1 (LET_TAC),5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TERM_UNION; MEM; GSYM EX_MEM]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Handy lemma for using it in a sequent.                                    *)
(* ------------------------------------------------------------------------- *)

let ALL_BOOL_TERM_UNION = Miz3_inline.prove
 (`ALL (\a. a has_type Bool) l1 /\ ALL (\a. a has_type Bool) l2
   ==> ALL (\a. a has_type Bool) (TERM_UNION l1 l2)`,
  ("@binding:Model/syntax.ml:262:4:ALL_BOOL_TERM_UNION:0", {miz|parameter l1 l2 be (term)list;
(ALL:(term->bool)->(term)list->bool)
(\(a:term). (a:term) has_type (Bool:type))
(l1:(term)list) /\
(ALL:(term->bool)->(term)list->bool)
(\(a:term). (a:term) has_type (Bool:type))
(l2:(term)list)
==> (ALL:(term->bool)->(term)list->bool)
    (\(a:term). (a:term) has_type (Bool:type))
    ((TERM_UNION:(term)list->(term)list->(term)list) (l1:(term)list)
    (l2:(term)list)) [1]
proof
  (!(x:term).
       (MEM:term->(term)list->bool) (x:term) (l1:(term)list)
       ==> (x:term) has_type (Bool:type)) /\
  (!(x:term).
       (MEM:term->(term)list->bool) (x:term) (l2:(term)list)
       ==> (x:term) has_type (Bool:type))
  ==> (!(x:term).
           (MEM:term->(term)list->bool) (x:term)
           ((TERM_UNION:(term)list->(term)list->(term)list)
            (l1:(term)list)
           (l2:(term)list))
           ==> (x:term) has_type (Bool:type)) [2]
    by MESON_TAC [TERM_UNION_NONEW];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ALL_MEM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Whether a variable/constant is free in a term.                            *)
(* ------------------------------------------------------------------------- *)

let VFREE_IN = define
  `(VFREE_IN v (Var x ty) <=> (Var x ty = v)) /\
   (VFREE_IN v (Equal ty) <=> (Equal ty = v)) /\
   (VFREE_IN v (Select ty) <=> (Select ty = v)) /\
   (VFREE_IN v (Comb s t) <=> VFREE_IN v s \/ VFREE_IN v t) /\
   (VFREE_IN v (Abs x ty t) <=> ~(Var x ty = v) /\ VFREE_IN v t)`;;

let VFREE_IN_RACONV = Miz3_inline.prove
 (`!env p. RACONV env p
           ==> !x ty. VFREE_IN (Var x ty) (FST p) /\
                      ~(?y. MEM (Var x ty,y) env) <=>
                      VFREE_IN (Var x ty) (SND p) /\
                      ~(?y. MEM (y,Var x ty) env)`,
  ("@binding:Model/syntax.ml:278:4:VFREE_IN_RACONV:0", {miz|forall env p.
    RACONV env p
    ==> (forall x ty.
             VFREE_IN (Var x ty) (FST p) /\
             ~(exists y. MEM (Var x ty,y) env) <=>
             VFREE_IN (Var x ty) (SND p) /\
             ~(exists y. MEM (y,Var x ty) env))
proof
  (forall env x1 ty1 x2 ty2.
       ALPHAVARS env (Var x1 ty1,Var x2 ty2)
       ==> (forall x ty.
                (x1 = x /\ ty1 = ty) /\ ~(exists y. MEM (Var x ty,y) env) <=>
                (x2 = x /\ ty2 = ty) /\ ~(exists y. MEM (y,Var x ty) env))) /\
  (forall env s1 t1 s2 t2.
       (forall x ty.
            VFREE_IN (Var x ty) s1 /\ ~(exists y. MEM (Var x ty,y) env) <=>
            VFREE_IN (Var x ty) s2 /\ ~(exists y. MEM (y,Var x ty) env)) /\
       (forall x ty.
            VFREE_IN (Var x ty) t1 /\ ~(exists y. MEM (Var x ty,y) env) <=>
            VFREE_IN (Var x ty) t2 /\ ~(exists y. MEM (y,Var x ty) env))
       ==> (forall x ty.
                (VFREE_IN (Var x ty) s1 \/ VFREE_IN (Var x ty) t1) /\
                ~(exists y. MEM (Var x ty,y) env) <=>
                (VFREE_IN (Var x ty) s2 \/ VFREE_IN (Var x ty) t2) /\
                ~(exists y. MEM (y,Var x ty) env))) /\
  (forall env x1 ty1 t1 x2 ty2 t2.
       ty1 = ty2 /\
       (forall x ty.
            VFREE_IN (Var x ty) t1 /\
            ~(exists y.
                  (x = x1 /\ ty = ty1) /\ y = Var x2 ty2 \/
                  MEM (Var x ty,y) env) <=>
            VFREE_IN (Var x ty) t2 /\
            ~(exists y.
                  y = Var x1 ty1 /\ x = x2 /\ ty = ty2 \/
                  MEM (y,Var x ty) env))
       ==> (forall x ty.
                (~(x1 = x /\ ty1 = ty) /\ VFREE_IN (Var x ty) t1) /\
                ~(exists y. MEM (Var x ty,y) env) <=>
                (~(x2 = x /\ ty2 = ty) /\ VFREE_IN (Var x ty) t2) /\
                ~(exists y. MEM (y,Var x ty) env))) [sufficient3]
  proof
    thus forall env x1 ty1 x2 ty2.
        ALPHAVARS env (Var x1 ty1,Var x2 ty2)
        ==> (forall x ty.
                 (x1 = x /\ ty1 = ty) /\ ~(exists y. MEM (Var x ty,y) env) <=>
                 (x2 = x /\ ty2 = ty) /\ ~(exists y. MEM (y,Var x ty) env))
    proof
      (forall x1 ty1 x2 ty2.
           x1 = x2 /\ ty1 = ty2
           ==> (!(x :(char)list).
                (!(ty :type). x1 = x /\ ty1 = ty <=> x2 = x /\ ty2 = ty))) /\
      (forall p1 p2 a1.
           (forall x1 ty1 x2 ty2.
                ALPHAVARS a1 (Var x1 ty1,Var x2 ty2)
                ==> (!(x :(char)list).
                     (!(ty :type).
                      (x1 = x /\ ty1 = ty) /\
                      ~(exists y. MEM (Var x ty,y) a1) <=>
                      (x2 = x /\ ty2 = ty) /\
                      ~(exists y. MEM (y,Var x ty) a1))))
           ==> (forall x1 ty1 x2 ty2.
                    Var x1 ty1 = p1 /\ Var x2 ty2 = p2 \/
                    ~(p1 = Var x1 ty1) /\
                    ~(p2 = Var x2 ty2) /\
                    ALPHAVARS a1 (Var x1 ty1,Var x2 ty2)
                    ==> (!(x :(char)list).
                         (!(ty :type).
                          (x1 = x /\ ty1 = ty) /\
                          ~(exists y.
                                Var x ty = p1 /\ y = p2 \/
                                MEM (Var x ty,y) a1) <=>
                          (x2 = x /\ ty2 = ty) /\
                          ~(exists y.
                                y = p1 /\ Var x ty = p2 \/
                                MEM (y,Var x ty) a1))))) [sufficient6]
      proof
        thus forall x1 ty1 x2 ty2.
            x1 = x2 /\ ty1 = ty2
            ==> (!(x :(char)list).
                 (!(ty :type). x1 = x /\ ty1 = ty <=> x2 = x /\ ty2 = ty)) by MESON_TAC [];
        thus forall p1 p2 a1.
            (forall x1 ty1 x2 ty2.
                 ALPHAVARS a1 (Var x1 ty1,Var x2 ty2)
                 ==> (forall x ty.
                          (x1 = x /\ ty1 = ty) /\
                          ~(exists y. MEM (Var x ty,y) a1) <=>
                          (x2 = x /\ ty2 = ty) /\
                          ~(exists y. MEM (y,Var x ty) a1)))
            ==> (forall x1 ty1 x2 ty2.
                     Var x1 ty1 = p1 /\ Var x2 ty2 = p2 \/
                     ~(p1 = Var x1 ty1) /\
                     ~(p2 = Var x2 ty2) /\
                     ALPHAVARS a1 (Var x1 ty1,Var x2 ty2)
                     ==> (forall x ty.
                              (x1 = x /\ ty1 = ty) /\
                              ~(exists y.
                                    Var x ty = p1 /\ y = p2 \/
                                    MEM (Var x ty,y) a1) <=>
                              (x2 = x /\ ty2 = ty) /\
                              ~(exists y.
                                    y = p1 /\ Var x ty = p2 \/
                                    MEM (y,Var x ty) a1)))
        proof
          let p1 p2 be term;
          let a1 be (term#term)list;
          now [sufficient7]
            let x1 x2 be (char)list;
            let ty1 ty2 be type;
            thus (ALPHAVARS a1 (Var x1 ty1,Var x2 ty2)
             ==> (forall x ty.
                      (x1 = x /\ ty1 = ty) /\ ~(exists y. MEM (Var x ty,y) a1) <=>
                      (x2 = x /\ ty2 = ty) /\ ~(exists y. MEM (y,Var x ty) a1)))
            ==> Var x1 ty1 = p1 /\ Var x2 ty2 = p2 \/
                ~(p1 = Var x1 ty1) /\
                ~(p2 = Var x2 ty2) /\
                ALPHAVARS a1 (Var x1 ty1,Var x2 ty2)
            ==> (forall x ty.
                     (x1 = x /\ ty1 = ty) /\
                     ~(exists y. Var x ty = p1 /\ y = p2 \/ MEM (Var x ty,y) a1) <=>
                     (x2 = x /\ ty2 = ty) /\
                     ~(exists y. y = p1 /\ Var x ty = p2 \/ MEM (y,Var x ty) a1)) by MESON_TAC [];
          end;
        qed by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient7;
      end;
      (forall x1 ty1 x2 ty2.
           Var x1 ty1 = Var x2 ty2
           ==> (forall x ty.
                    (x1 = x /\ ty1 = ty) /\
                    ~(exists y. MEM (Var x ty,y) ([] :(term#term)list)) <=>
                    (x2 = x /\ ty2 = ty) /\
                    ~(exists y. MEM (y,Var x ty) ([] :(term#term)list)))) /\
      (forall a0 a1.
           (forall x1 ty1 x2 ty2.
                ALPHAVARS a1 (Var x1 ty1,Var x2 ty2)
                ==> (forall x ty.
                         (x1 = x /\ ty1 = ty) /\
                         ~(exists y. MEM (Var x ty,y) a1) <=>
                         (x2 = x /\ ty2 = ty) /\
                         ~(exists y. MEM (y,Var x ty) a1)))
           ==> (forall x1 ty1 x2 ty2.
                    Var x1 ty1,Var x2 ty2 = a0 \/
                    ~(FST a0 = Var x1 ty1) /\
                    ~(SND a0 = Var x2 ty2) /\
                    ALPHAVARS a1 (Var x1 ty1,Var x2 ty2)
                    ==> (forall x ty.
                             (x1 = x /\ ty1 = ty) /\
                             ~(exists y. MEM (Var x ty,y) (CONS a0 a1)) <=>
                             (x2 = x /\ ty2 = ty) /\
                             ~(exists y. MEM (y,Var x ty) (CONS a0 a1))))) [sufficient5] by REWRITE_TAC [MEM; FORALL_PAIR_THM; term_INJ; PAIR_EQ], sufficient6;
      (forall x1 ty1 x2 ty2.
           ALPHAVARS ([] :(term#term)list) (Var x1 ty1,Var x2 ty2)
           ==> (forall x ty.
                    (x1 = x /\ ty1 = ty) /\
                    ~(exists y. MEM (Var x ty,y) ([] :(term#term)list)) <=>
                    (x2 = x /\ ty2 = ty) /\
                    ~(exists y. MEM (y,Var x ty) ([] :(term#term)list)))) /\
      (forall a0 a1.
           (forall x1 ty1 x2 ty2.
                ALPHAVARS a1 (Var x1 ty1,Var x2 ty2)
                ==> (forall x ty.
                         (x1 = x /\ ty1 = ty) /\
                         ~(exists y. MEM (Var x ty,y) a1) <=>
                         (x2 = x /\ ty2 = ty) /\
                         ~(exists y. MEM (y,Var x ty) a1)))
           ==> (forall x1 ty1 x2 ty2.
                    ALPHAVARS (CONS a0 a1) (Var x1 ty1,Var x2 ty2)
                    ==> (forall x ty.
                             (x1 = x /\ ty1 = ty) /\
                             ~(exists y. MEM (Var x ty,y) (CONS a0 a1)) <=>
                             (x2 = x /\ ty2 = ty) /\
                             ~(exists y. MEM (y,Var x ty) (CONS a0 a1))))) [sufficient4] by REWRITE_TAC [ALPHAVARS], sufficient5;
    qed by MATCH_MP_TAC list_INDUCT, sufficient4;
    thus (forall env s1 t1 s2 t2.
         (forall x ty.
              VFREE_IN (Var x ty) s1 /\ ~(exists y. MEM (Var x ty,y) env) <=>
              VFREE_IN (Var x ty) s2 /\ ~(exists y. MEM (y,Var x ty) env)) /\
         (forall x ty.
              VFREE_IN (Var x ty) t1 /\ ~(exists y. MEM (Var x ty,y) env) <=>
              VFREE_IN (Var x ty) t2 /\ ~(exists y. MEM (y,Var x ty) env))
         ==> (forall x ty.
                  (VFREE_IN (Var x ty) s1 \/ VFREE_IN (Var x ty) t1) /\
                  ~(exists y. MEM (Var x ty,y) env) <=>
                  (VFREE_IN (Var x ty) s2 \/ VFREE_IN (Var x ty) t2) /\
                  ~(exists y. MEM (y,Var x ty) env))) /\
    (forall env x1 ty1 t1 x2 ty2 t2.
         ty1 = ty2 /\
         (forall x ty.
              VFREE_IN (Var x ty) t1 /\
              ~(exists y.
                    (x = x1 /\ ty = ty1) /\ y = Var x2 ty2 \/
                    MEM (Var x ty,y) env) <=>
              VFREE_IN (Var x ty) t2 /\
              ~(exists y.
                    y = Var x1 ty1 /\ x = x2 /\ ty = ty2 \/
                    MEM (y,Var x ty) env))
         ==> (forall x ty.
                  (~(x1 = x /\ ty1 = ty) /\ VFREE_IN (Var x ty) t1) /\
                  ~(exists y. MEM (Var x ty,y) env) <=>
                  (~(x2 = x /\ ty2 = ty) /\ VFREE_IN (Var x ty) t2) /\
                  ~(exists y. MEM (y,Var x ty) env))) by MESON_TAC [];
  end;
  (forall env x1 ty1 x2 ty2.
       ALPHAVARS env (Var x1 ty1,Var x2 ty2)
       ==> (forall x ty.
                Var x1 ty1 = Var x ty /\
                ~(exists y. MEM (Var x ty,y) env) <=>
                Var x2 ty2 = Var x ty /\
                ~(exists y. MEM (y,Var x ty) env))) /\
  (forall env s1 t1 s2 t2.
       (forall x ty.
            VFREE_IN (Var x ty) s1 /\ ~(exists y. MEM (Var x ty,y) env) <=>
            VFREE_IN (Var x ty) s2 /\ ~(exists y. MEM (y,Var x ty) env)) /\
       (forall x ty.
            VFREE_IN (Var x ty) t1 /\ ~(exists y. MEM (Var x ty,y) env) <=>
            VFREE_IN (Var x ty) t2 /\ ~(exists y. MEM (y,Var x ty) env))
       ==> (forall x ty.
                (VFREE_IN (Var x ty) s1 \/ VFREE_IN (Var x ty) t1) /\
                ~(exists y. MEM (Var x ty,y) env) <=>
                (VFREE_IN (Var x ty) s2 \/ VFREE_IN (Var x ty) t2) /\
                ~(exists y. MEM (y,Var x ty) env))) /\
  (forall env x1 ty1 t1 x2 ty2 t2.
       ty1 = ty2 /\
       (forall x ty.
            VFREE_IN (Var x ty) t1 /\
            ~(exists y.
                  MEM (Var x ty,y) (CONS (Var x1 ty1,Var x2 ty2) env)) <=>
            VFREE_IN (Var x ty) t2 /\
            ~(exists y.
                  MEM (y,Var x ty) (CONS (Var x1 ty1,Var x2 ty2) env)))
       ==> (forall x ty.
                (~(Var x1 ty1 = Var x ty) /\ VFREE_IN (Var x ty) t1) /\
                ~(exists y. MEM (Var x ty,y) env) <=>
                (~(Var x2 ty2 = Var x ty) /\ VFREE_IN (Var x ty) t2) /\
                ~(exists y. MEM (y,Var x ty) env))) [sufficient2] by REWRITE_TAC [PAIR_EQ; term_INJ; MEM], sufficient3;
  (forall env x1 ty1 x2 ty2.
       ALPHAVARS env (Var x1 ty1,Var x2 ty2)
       ==> (forall x ty.
                VFREE_IN (Var x ty) (FST (Var x1 ty1,Var x2 ty2)) /\
                ~(exists y. MEM (Var x ty,y) env) <=>
                VFREE_IN (Var x ty) (SND (Var x1 ty1,Var x2 ty2)) /\
                ~(exists y. MEM (y,Var x ty) env))) /\
  (forall env ty x ty'.
       VFREE_IN (Var x ty') (FST (Equal ty,Equal ty)) /\
       ~(exists y. MEM (Var x ty',y) env) <=>
       VFREE_IN (Var x ty') (SND (Equal ty,Equal ty)) /\
       ~(exists y. MEM (y,Var x ty') env)) /\
  (forall env ty x ty'.
       VFREE_IN (Var x ty') (FST (Select ty,Select ty)) /\
       ~(exists y. MEM (Var x ty',y) env) <=>
       VFREE_IN (Var x ty') (SND (Select ty,Select ty)) /\
       ~(exists y. MEM (y,Var x ty') env)) /\
  (forall env s1 t1 s2 t2.
       (forall x ty.
            VFREE_IN (Var x ty) (FST (s1,s2)) /\
            ~(exists y. MEM (Var x ty,y) env) <=>
            VFREE_IN (Var x ty) (SND (s1,s2)) /\
            ~(exists y. MEM (y,Var x ty) env)) /\
       (forall x ty.
            VFREE_IN (Var x ty) (FST (t1,t2)) /\
            ~(exists y. MEM (Var x ty,y) env) <=>
            VFREE_IN (Var x ty) (SND (t1,t2)) /\
            ~(exists y. MEM (y,Var x ty) env))
       ==> (forall x ty.
                VFREE_IN (Var x ty) (FST (Comb s1 t1,Comb s2 t2)) /\
                ~(exists y. MEM (Var x ty,y) env) <=>
                VFREE_IN (Var x ty) (SND (Comb s1 t1,Comb s2 t2)) /\
                ~(exists y. MEM (y,Var x ty) env))) /\
  (forall env x1 ty1 t1 x2 ty2 t2.
       ty1 = ty2 /\
       (forall x ty.
            VFREE_IN (Var x ty) (FST (t1,t2)) /\
            ~(exists y.
                  MEM (Var x ty,y) (CONS (Var x1 ty1,Var x2 ty2) env)) <=>
            VFREE_IN (Var x ty) (SND (t1,t2)) /\
            ~(exists y.
                  MEM (y,Var x ty) (CONS (Var x1 ty1,Var x2 ty2) env)))
       ==> (forall x ty.
                VFREE_IN (Var x ty) (FST (Abs x1 ty1 t1,Abs x2 ty2 t2)) /\
                ~(exists y. MEM (Var x ty,y) env) <=>
                VFREE_IN (Var x ty) (SND (Abs x1 ty1 t1,Abs x2 ty2 t2)) /\
                ~(exists y. MEM (y,Var x ty) env))) [sufficient] by REWRITE_TAC [VFREE_IN; term_DISTINCT], sufficient2;
qed by MATCH_MP_TAC RACONV_INDUCT, sufficient;
|miz}));;

let VFREE_IN_ACONV = Miz3_inline.prove
 (`!s t x t. ACONV s t ==> (VFREE_IN (Var x ty) s <=> VFREE_IN (Var x ty) t)`,
  ("@binding:Model/syntax.ml:293:4:VFREE_IN_ACONV:0", {miz|parameter ty be type;
!s (t:?174906) x t. (ACONV s t ==> (VFREE_IN (Var x ty) s <=> VFREE_IN (Var x ty) t))
proof
  let s be term;
  let t be ?174906;
  let x be (char)list;
  let t be term;
  RACONV [] (s,t) ==> (VFREE_IN (Var x ty) s <=> VFREE_IN (Var x ty) t) [sufficient] by (DISCH_THEN ((o) MP_TAC (MATCH_MP VFREE_IN_RACONV)) THEN SIMP_TAC [MEM; FST; SND]);
qed by REWRITE_TAC [ACONV], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Auxiliary association list function.                                      *)
(* ------------------------------------------------------------------------- *)

let REV_ASSOCD = define
  `(REV_ASSOCD a [] d = d) /\
   (REV_ASSOCD a (CONS (x,y) t) d =
        if y = a then x else REV_ASSOCD a t d)`;;

(* ------------------------------------------------------------------------- *)
(* Substition of types in types.                                             *)
(* ------------------------------------------------------------------------- *)

let TYPE_SUBST = define
 `(TYPE_SUBST i (Tyvar v) = REV_ASSOCD (Tyvar v) i (Tyvar v)) /\
  (TYPE_SUBST i Bool = Bool) /\
  (TYPE_SUBST i Ind = Ind) /\
  (TYPE_SUBST i (Fun ty1 ty2) = Fun (TYPE_SUBST i ty1) (TYPE_SUBST i ty2))`;;

(* ------------------------------------------------------------------------- *)
(* Variant function. Deliberately underspecified at the moment. In a bid to  *)
(* expunge use of sets, just pick it distinct from what's free in a term.    *)
(* ------------------------------------------------------------------------- *)

let VFREE_IN_FINITE = Miz3_inline.prove
 (`!t. FINITE {x | VFREE_IN x t}`,
  ("@binding:Model/syntax.ml:323:4:VFREE_IN_FINITE:0", {miz|forall t. FINITE {x | VFREE_IN x t}
proof
  (forall a0 a1. FINITE {Var a0 a1}) /\
  (forall a. FINITE {Equal a}) /\
  (forall a. FINITE {Select a}) /\
  (forall a0 a1.
       FINITE {x | VFREE_IN x a0} /\ FINITE {x | VFREE_IN x a1}
       ==> FINITE ({x | VFREE_IN x a0} UNION {x | VFREE_IN x a1})) /\
  (forall a0 a1 a2.
       FINITE {x | VFREE_IN x a2}
       ==> FINITE ({x | ~(Var a0 a1 = x)} INTER {x | VFREE_IN x a2})) [sufficient3] by SIMP_TAC [FINITE_INSERT; FINITE_RULES; FINITE_UNION; FINITE_INTER];
  (forall a0 a1. FINITE {x | Var a0 a1 = x}) /\
  (forall a. FINITE {x | Equal a = x}) /\
  (forall a. FINITE {x | Select a = x}) /\
  (forall a0 a1.
       FINITE {x | VFREE_IN x a0} /\ FINITE {x | VFREE_IN x a1}
       ==> FINITE {x | VFREE_IN x a0 \/ VFREE_IN x a1}) /\
  (forall a0 a1 a2.
       FINITE {x | VFREE_IN x a2}
       ==> FINITE {x | ~(Var a0 a1 = x) /\ VFREE_IN x a2}) [sufficient2] by REWRITE_TAC
    [SET_RULE `{x | a = x} = {a}`;
    SET_RULE `{x | P x \/ Q x} = {x | P x} UNION {x | Q x}`;
    SET_RULE `{x | P x /\ Q x} = {x | P x} INTER {x | Q x}`], sufficient3;
  (forall a0 a1. FINITE {x | VFREE_IN x (Var a0 a1)}) /\
  (forall a. FINITE {x | VFREE_IN x (Equal a)}) /\
  (forall a. FINITE {x | VFREE_IN x (Select a)}) /\
  (forall a0 a1.
       FINITE {x | VFREE_IN x a0} /\ FINITE {x | VFREE_IN x a1}
       ==> FINITE {x | VFREE_IN x (Comb a0 a1)}) /\
  (forall a0 a1 a2.
       FINITE {x | VFREE_IN x a2}
       ==> FINITE {x | VFREE_IN x (Abs a0 a1 a2)}) [sufficient] by REWRITE_TAC [VFREE_IN], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let VFREE_IN_FINITE_ALT = Miz3_inline.prove
 (`!t ty. FINITE {x | VFREE_IN (Var x ty) t}`,
  ("@binding:Model/syntax.ml:331:4:VFREE_IN_FINITE_ALT:0", {miz|forall t ty. FINITE {x | VFREE_IN (Var x ty) t}
proof
  let t be term;
  let ty be type;
  exists t'. FINITE t' /\ {x | VFREE_IN (Var x ty) t} SUBSET t' [sufficient]
  proof
    take IMAGE (\(Var x ty). x) {x | VFREE_IN x t};
    forall x.
        VFREE_IN (Var x ty) t
        ==> (exists x'. x = (\(Var x ty). x) x' /\ VFREE_IN x' t) [sufficient3]
    proof
      let x be (char)list;
      assume VFREE_IN (Var x ty) t [hyp];
      take Var x ty;
    qed by (CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC []), hyp;
    {x | VFREE_IN (Var x ty) t} SUBSET
    IMAGE (\(Var x ty). x) {x | VFREE_IN x t} [sufficient2] by REWRITE_TAC [SUBSET; IN_IMAGE; IN_ELIM_THM], sufficient3;
  qed by SIMP_TAC [VFREE_IN_FINITE; FINITE_IMAGE], sufficient2;
qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
|miz}));;

let VARIANT_EXISTS = Miz3_inline.prove
 (`!t x:string ty. ?x'. ~(VFREE_IN (Var x' ty) t)`,
  ("@binding:Model/syntax.ml:341:4:VARIANT_EXISTS:0", {miz|!t (x:(char)list) ty. (exists x'. ~VFREE_IN (Var x' ty) t)
proof
  let t be term;
  let x be (char)list;
  let ty be type;
  INFINITE ((:(char)list) DIFF {x | VFREE_IN (Var x ty) t})
  ==> (exists x'. ~VFREE_IN (Var x' ty) t) [sufficient3] by (DISCH_THEN ((o) MP_TAC (MATCH_MP INFINITE_NONEMPTY)) THEN REWRITE_TAC [GSYM MEMBER_NOT_EMPTY; IN_DIFF; IN_ELIM_THM; IN_UNIV]);
  INFINITE (:(char)list) /\ FINITE {x | VFREE_IN (Var x ty) t}
  ==> (exists x'. ~VFREE_IN (Var x' ty) t) [sufficient2] by DISCH_THEN ((o) MP_TAC (MATCH_MP INFINITE_DIFF_FINITE)), sufficient3;
  FINITE {x | VFREE_IN (Var x ty) t}
  ==> (exists x'. ~VFREE_IN (Var x' ty) t) [sufficient] by DISCH_THEN ((o) MP_TAC (CONJ string_INFINITE)), sufficient2;
qed by MP_TAC
  (SPECL [`t:term`; `ty:type`] VFREE_IN_FINITE_ALT), sufficient;
|miz}));;

let VARIANT = new_specification ["VARIANT"]
 (PURE_REWRITE_RULE[SKOLEM_THM] VARIANT_EXISTS);;

(* ------------------------------------------------------------------------- *)
(* Term substitution.                                                        *)
(* ------------------------------------------------------------------------- *)

let VSUBST = define
  `(VSUBST ilist (Var x ty) = REV_ASSOCD (Var x ty) ilist (Var x ty)) /\
   (VSUBST ilist (Equal ty) = Equal ty) /\
   (VSUBST ilist (Select ty) = Select ty) /\
   (VSUBST ilist (Comb s t) = Comb (VSUBST ilist s) (VSUBST ilist t)) /\
   (VSUBST ilist (Abs x ty t) =
        let ilist' = FILTER (\(s',s). ~(s = Var x ty)) ilist in
        let t' = VSUBST ilist' t in
        if EX (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t) ilist'
        then let z = VARIANT t' x ty in
             let ilist'' = CONS (Var z ty,Var x ty) ilist' in
             Abs z ty (VSUBST ilist'' t)
        else Abs x ty t')`;;

(* ------------------------------------------------------------------------- *)
(* Preservation of type.                                                     *)
(* ------------------------------------------------------------------------- *)

let VSUBST_HAS_TYPE = Miz3_inline.prove
 (`!tm ty ilist.
        tm has_type ty /\
        (!s s'. MEM (s',s) ilist ==> ?x ty. (s = Var x ty) /\ s' has_type ty)
        ==> (VSUBST ilist tm) has_type ty`,
  ("@binding:Model/syntax.ml:375:4:VSUBST_HAS_TYPE:0", {miz|!tm ty ilist.
    tm has_type ty /\
    (!s s'.
         MEM (s',s) ilist ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> VSUBST ilist tm has_type ty [1]
proof
  !x ty tty ilist.
      Var x ty has_type tty /\
      (!s s'.
           MEM (s',s) ilist ==> (?x ty. s = Var x ty /\ s' has_type ty))
      ==> REV_ASSOCD (Var x ty) ilist (Var x ty) has_type tty [2]
  proof
    let x be (char)list;
    let ty tty be type;
    Var x ty has_type tty
    ==> (!p1 p2 a1.
    (Var x ty has_type tty /\
    (!s s'. MEM (s',s) a1 ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> REV_ASSOCD (Var x ty) a1 (Var x ty) has_type tty)
    ==> Var x ty has_type tty /\
       (?x ty. p2 = Var x ty /\ p1 has_type ty) /\
       (!s s'.
            MEM (s',s) a1 ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> (if p2 = Var x ty
        then p1
        else REV_ASSOCD (Var x ty) a1 (Var x ty)) has_type
       tty) [3]
    proof
      assume Var x ty has_type tty [4];
      !u s ilist.
          ((!s s'.
                MEM (s',s) ilist
                ==> (?x ty. s = Var x ty /\ s' has_type ty))
           ==> REV_ASSOCD (Var x ty) ilist (Var x ty) has_type ty)
          ==> (?x ty. u = Var x ty /\ s has_type ty) /\
              (!s s'.
                   MEM (s',s) ilist
                   ==> (?x ty. s = Var x ty /\ s' has_type ty))
          ==> (if u = Var x ty
               then s
               else REV_ASSOCD (Var x ty) ilist (Var x ty)) has_type
              ty [5]
      proof
        let u s be term;
        let ilist be (term#term)list;
        ((!s s'.
              MEM (s',s) ilist
              ==> (?x ty. s = Var x ty /\ s' has_type ty))
         ==> REV_ASSOCD (Var x ty) ilist (Var x ty) has_type ty)
        ==> (?x ty. u = Var x ty /\ s has_type ty) /\
            (!s s'.
                 MEM (s',s) ilist
                 ==> (?x ty. s = Var x ty /\ s' has_type ty))
        ==> (if u = Var x ty
             then s
             else REV_ASSOCD (Var x ty) ilist (Var x ty)) has_type
            ty [6]
        proof
          assume (!s s'.
                      MEM (s',s) ilist
                      ==> (?x ty. s = Var x ty /\ s' has_type ty))
                 ==> REV_ASSOCD (Var x ty) ilist (Var x ty) has_type ty [7];
          (!s s'.
               MEM (s',s) ilist
               ==> (?x ty. s = Var x ty /\ s' has_type ty))
          ==> (?x ty. u = Var x ty /\ s has_type ty)
          ==> (if u = Var x ty
               then s
               else REV_ASSOCD (Var x ty) ilist (Var x ty)) has_type
              ty [8]
          proof
            assume !s s'.
                       MEM (s',s) ilist
                       ==> (?x ty. s = Var x ty /\ s' has_type ty) [9];
            assume ?x ty. u = Var x ty /\ s has_type ty [10];
            !y.
                (?ty. u = Var y ty /\ s has_type ty)
                ==> (if u = Var x ty
                     then s
                     else REV_ASSOCD (Var x ty) ilist (Var x ty)) has_type
                    ty [11]
            proof
              let y be (char)list;
              !aty.
                  u = Var y aty /\ s has_type aty
                  ==> (if u = Var x ty
                       then s
                       else REV_ASSOCD (Var x ty) ilist (Var x ty)) has_type
                      ty [12]
              proof
                let aty be type;
                s has_type aty
                ==> (if Var y aty = Var x ty
                     then s
                     else REV_ASSOCD (Var x ty) ilist (Var x ty)) has_type
                    ty [13]
                proof
                  assume s has_type aty [14];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [term_INJ]),7,9,14;
              qed
                by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)),7,9,13;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "aty:type") MP_TAC)),7,9,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "y:string") MP_TAC)),7,10,9,11;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC)),7,8;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),6;
      !p1 p2 a1.
          ((!s s'.
                MEM (s',s) a1
                ==> (?x ty. s = Var x ty /\ s' has_type ty))
           ==> REV_ASSOCD (Var x ty) a1 (Var x ty) has_type ty)
          ==> (?x ty. p2 = Var x ty /\ p1 has_type ty) /\
              (!s s'.
                   MEM (s',s) a1
                   ==> (?x ty. s = Var x ty /\ s' has_type ty))
          ==> (if p2 = Var x ty
               then p1
               else REV_ASSOCD (Var x ty) a1 (Var x ty)) has_type
              ty [15] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "s:term";
  parse_term "u:term";
  parse_term "ilist:(term#term)list"]),5;
      ty = tty
      ==> (!p1 p2 a1.
               ((!s s'.
                     MEM (s',s) a1
                     ==> (?x ty. s = Var x ty /\ s' has_type ty))
                ==> REV_ASSOCD (Var x ty) a1 (Var x ty) has_type tty)
               ==> (?x ty. p2 = Var x ty /\ p1 has_type ty) /\
                   (!s s'.
                        MEM (s',s) a1
                        ==> (?x ty. s = Var x ty /\ s' has_type ty))
               ==> (if p2 = Var x ty
                    then p1
                    else REV_ASSOCD (Var x ty) a1 (Var x ty)) has_type
                   tty) [16]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),15;
      (?n. x = n) /\ ty = tty
      ==> (!p1 p2 a1.
               ((!s s'.
                     MEM (s',s) a1
                     ==> (?x ty. s = Var x ty /\ s' has_type ty))
                ==> REV_ASSOCD (Var x ty) a1 (Var x ty) has_type tty)
               ==> (?x ty. p2 = Var x ty /\ p1 has_type ty) /\
                   (!s s'.
                        MEM (s',s) a1
                        ==> (?x ty. s = Var x ty /\ s' has_type ty))
               ==> (if p2 = Var x ty
                    then p1
                    else REV_ASSOCD (Var x ty) a1 (Var x ty)) has_type
                   tty) [17]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM EXISTS_REFL]),16;
      (?n. Var x ty = Var n tty) \/
      (?ty'. Var x ty = Equal ty' /\ tty = Fun ty' (Fun ty' Bool)) \/
      (?ty'. Var x ty = Select ty' /\ tty = Fun (Fun ty' Bool) ty') \/
      (?s t dty.
           Var x ty = Comb s t /\
           s has_type Fun dty tty /\
           t has_type dty) \/
      (?n dty t rty.
           Var x ty = Abs n dty t /\
           tty = Fun dty rty /\
           t has_type rty)
      ==> (!p1 p2 a1.
               ((!s s'.
                     MEM (s',s) a1
                     ==> (?x ty. s = Var x ty /\ s' has_type ty))
                ==> REV_ASSOCD (Var x ty) a1 (Var x ty) has_type tty)
               ==> (?x ty. p2 = Var x ty /\ p1 has_type ty) /\
                   (!s s'.
                        MEM (s',s) a1
                        ==> (?x ty. s = Var x ty /\ s' has_type ty))
               ==> (if p2 = Var x ty
                    then p1
                    else REV_ASSOCD (Var x ty) a1 (Var x ty)) has_type
                   tty) [18]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_DISTINCT; term_INJ; LEFT_EXISTS_AND_THM]),17;
      !p1 p2 a1.
          ((!s s'.
                MEM (s',s) a1
                ==> (?x ty. s = Var x ty /\ s' has_type ty))
           ==> REV_ASSOCD (Var x ty) a1 (Var x ty) has_type tty)
          ==> (?x ty. p2 = Var x ty /\ p1 has_type ty) /\
              (!s s'.
                   MEM (s',s) a1
                   ==> (?x ty. s = Var x ty /\ s' has_type ty))
          ==> (if p2 = Var x ty
               then p1
               else REV_ASSOCD (Var x ty) a1 (Var x ty)) has_type
              tty [19]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [has_type_CASES]))),4,18;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,19;
    ~(Var x ty has_type tty)
    ==> (!p1 p2 a1.
    (Var x ty has_type tty /\
    (!s s'. MEM (s',s) a1 ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> REV_ASSOCD (Var x ty) a1 (Var x ty) has_type tty)
    ==> Var x ty has_type tty /\
       (?x ty. p2 = Var x ty /\ p1 has_type ty) /\
       (!s s'.
            MEM (s',s) a1 ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> (if p2 = Var x ty
        then p1
        else REV_ASSOCD (Var x ty) a1 (Var x ty)) has_type
       tty) [20]
    proof
      assume ~(Var x ty has_type tty) [21];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),21;
    !p1 p2 a1.
    (Var x ty has_type tty /\
    (!s s'. MEM (s',s) a1 ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> REV_ASSOCD (Var x ty) a1 (Var x ty) has_type tty)
    ==> Var x ty has_type tty /\
    (?x ty. p2 = Var x ty /\ p1 has_type ty) /\
    (!s s'. MEM (s',s) a1 ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> (if p2 = Var x ty then p1 else REV_ASSOCD (Var x ty) a1 (Var x ty)) has_type
    tty [22]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "(Var x ty) has_type tty")),3,20;
    !p1 p2 a1.
    (Var x ty has_type tty /\
    (!s s'. MEM (s',s) a1 ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> REV_ASSOCD (Var x ty) a1 (Var x ty) has_type tty)
    ==> Var x ty has_type tty /\
    ((?s s'. s' = p1 /\ s = p2)
    ==> (?x ty. p2 = Var x ty /\ p1 has_type ty)) /\
    (!s s'. MEM (s',s) a1 ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> (if p2 = Var x ty then p1 else REV_ASSOCD (Var x ty) a1 (Var x ty)) has_type
    tty [23]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_EXISTS_AND_THM; EXISTS_REFL]),22;
    !p1 p2 a1.
    (Var x ty has_type tty /\
    (!s s'. MEM (s',s) a1 ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> REV_ASSOCD (Var x ty) a1 (Var x ty) has_type tty)
    ==> Var x ty has_type tty /\
    (!s s'.
       (s',s = p1,p2 ==> (?x ty. s = Var x ty /\ s' has_type ty)) /\
       (MEM (s',s) a1 ==> (?x ty. s = Var x ty /\ s' has_type ty)))
    ==> (if p2 = Var x ty then p1 else REV_ASSOCD (Var x ty) a1 (Var x ty)) has_type
    tty [24]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FORALL_AND_THM; LEFT_FORALL_IMP_THM; PAIR_EQ]),23;
    !p1 p2 a1.
    (Var x ty has_type tty /\
    (!s s'. MEM (s',s) a1 ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> REV_ASSOCD (Var x ty) a1 (Var x ty) has_type tty)
    ==> Var x ty has_type tty /\
    (!s s'.
       s',s = p1,p2 \/ MEM (s',s) a1
       ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> (if p2 = Var x ty then p1 else REV_ASSOCD (Var x ty) a1 (Var x ty)) has_type
    tty [25]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "a \\/ b ==> c <=> (a ==> c) /\\ (b ==> c)")]),24;
    (Var x ty has_type tty /\
    (!s s'. MEM (s',s) [] ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> REV_ASSOCD (Var x ty) [] (Var x ty) has_type tty) /\
    (!a0 a1.
    (Var x ty has_type tty /\
    (!s s'. MEM (s',s) a1 ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> REV_ASSOCD (Var x ty) a1 (Var x ty) has_type tty)
    ==> Var x ty has_type tty /\
    (!s s'.
        MEM (s',s) (CONS a0 a1)
        ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> REV_ASSOCD (Var x ty) (CONS a0 a1) (Var x ty) has_type tty) [26]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REV_ASSOCD; MEM; FORALL_PAIR_THM]),25;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC list_INDUCT),26;
  !a0 a1 ty ilist.
      Var a0 a1 has_type ty /\
      (!s s'.
           MEM (s',s) ilist ==> (?x ty. s = Var x ty /\ s' has_type ty))
      ==> REV_ASSOCD (Var a0 a1) ilist (Var a0 a1) has_type ty [27]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x:string"; parse_term "ty:type"; parse_term "tty:type"]),2;
  !a ty ilist.
      Equal a has_type ty /\
      (!s s'.
           MEM (s',s) ilist ==> (?x ty. s = Var x ty /\ s' has_type ty))
      ==> Equal a has_type ty [28] from SIMP_TAC [];
  !a ty ilist.
      Select a has_type ty /\
      (!s s'.
           MEM (s',s) ilist ==> (?x ty. s = Var x ty /\ s' has_type ty))
      ==> Select a has_type ty [29] from SIMP_TAC [];
  !s t.
      (!ty ilist.
           s has_type ty /\
           (!s s'.
                MEM (s',s) ilist
                ==> (?x ty. s = Var x ty /\ s' has_type ty))
           ==> VSUBST ilist s has_type ty) /\
      (!ty ilist.
           t has_type ty /\
           (!s s'.
                MEM (s',s) ilist
                ==> (?x ty. s = Var x ty /\ s' has_type ty))
           ==> VSUBST ilist t has_type ty)
      ==> (!ty ilist.
               Comb s t has_type ty /\
               (!s s'.
                    MEM (s',s) ilist
                    ==> (?x ty. s = Var x ty /\ s' has_type ty))
               ==> Comb (VSUBST ilist s) (VSUBST ilist t) has_type ty) [30]
  proof
    let s t be term;
    !ilist ty.
    (!s s'. MEM (s',s) ilist ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> Comb s t has_type ty
    ==> (!ty ilist.
       t has_type ty /\
       (!s s'.
            MEM (s',s) ilist
            ==> (?x ty. s = Var x ty /\ s' has_type ty))
       ==> VSUBST ilist t has_type ty)
    ==> (!ty ilist.
       s has_type ty /\
       (!s s'.
            MEM (s',s) ilist
            ==> (?x ty. s = Var x ty /\ s' has_type ty))
       ==> VSUBST ilist s has_type ty)
    ==> Comb (VSUBST ilist s) (VSUBST ilist t) has_type ty [31]
    proof
      let ilist be (term#term)list;
      let ty be type;
      assume !s s'.
                 MEM (s',s) ilist
                 ==> (?x ty. s = Var x ty /\ s' has_type ty) [32];
      assume Comb s t has_type ty [33];
      assume !ty ilist.
                 t has_type ty /\
                 (!s s'.
                      MEM (s',s) ilist
                      ==> (?x ty. s = Var x ty /\ s' has_type ty))
                 ==> VSUBST ilist t has_type ty [34];
      assume !ty ilist.
                 s has_type ty /\
                 (!s s'.
                      MEM (s',s) ilist
                      ==> (?x ty. s = Var x ty /\ s' has_type ty))
                 ==> VSUBST ilist s has_type ty [35];
      !dty.
          t has_type dty
          ==> s has_type Fun dty ty
          ==> Comb (VSUBST ilist s) (VSUBST ilist t) has_type ty [36]
      proof
        let dty be type;
        assume t has_type dty [37];
        assume s has_type Fun dty ty [38];
        s has_type Fun dty ty /\
        (!s s'.
             MEM (s',s) ilist
             ==> (?x ty. s = Var x ty /\ s' has_type ty)) [39]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),34,33,32,38,37;
        VSUBST ilist s has_type Fun dty ty [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),35,34,33,32,38,37,39;
        t has_type dty /\
        (!s s'.
             MEM (s',s) ilist
             ==> (?x ty. s = Var x ty /\ s' has_type ty)) [41]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),35,33,32,38,37;
        VSUBST ilist t has_type dty [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),35,34,33,32,38,37,41;
        VSUBST ilist s has_type Fun dty ty /\
        VSUBST ilist t has_type dty [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),35,34,33,32,38,37,40,42;
        ?dty.
            VSUBST ilist s has_type Fun dty ty /\
            VSUBST ilist t has_type dty [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "dty:type")),35,34,33,32,38,37,43;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (el 3 (CONJUNCTS has_type_RULES))),35,34,33,32,38,37,44;
      (?dty. s has_type Fun dty ty /\ t has_type dty)
      ==> Comb (VSUBST ilist s) (VSUBST ilist t) has_type ty [45]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "dty:type") STRIP_ASSUME_TAC)),35,34,33,32,36;
      (?s' t' dty.
           s = s' /\
           t = t' /\
           s' has_type Fun dty ty /\
           t' has_type dty)
      ==> Comb (VSUBST ilist s) (VSUBST ilist t) has_type ty [46]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),35,34,33,32,45;
      (?n. Comb s t = Var n ty) \/
      (?ty'. Comb s t = Equal ty' /\ ty = Fun ty' (Fun ty' Bool)) \/
      (?ty'. Comb s t = Select ty' /\ ty = Fun (Fun ty' Bool) ty') \/
      (?s' t' dty.
           Comb s t = Comb s' t' /\
           s' has_type Fun dty ty /\
           t' has_type dty) \/
      (?n dty t' rty.
           Comb s t = Abs n dty t' /\
           ty = Fun dty rty /\
           t' has_type rty)
      ==> Comb (VSUBST ilist s) (VSUBST ilist t) has_type ty [47]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [term_DISTINCT; term_INJ; GSYM CONJ_ASSOC]),35,34,33,32,46;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [has_type_CASES]))),35,34,33,32,47;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),31;
  !a0 a1.
      (!ty ilist.
           a0 has_type ty /\
           (!s s'.
                MEM (s',s) ilist
                ==> (?x ty. s = Var x ty /\ s' has_type ty))
           ==> VSUBST ilist a0 has_type ty) /\
      (!ty ilist.
           a1 has_type ty /\
           (!s s'.
                MEM (s',s) ilist
                ==> (?x ty. s = Var x ty /\ s' has_type ty))
           ==> VSUBST ilist a1 has_type ty)
      ==> (!ty ilist.
               Comb a0 a1 has_type ty /\
               (!s s'.
                    MEM (s',s) ilist
                    ==> (?x ty. s = Var x ty /\ s' has_type ty))
               ==> Comb (VSUBST ilist a0) (VSUBST ilist a1) has_type ty) [48]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "s:term"; parse_term "t:term"]),30;
  !t x ty.
      (!ty ilist.
           t has_type ty /\
           (!s s'.
                MEM (s',s) ilist
                ==> (?x ty. s = Var x ty /\ s' has_type ty))
           ==> VSUBST ilist t has_type ty)
      ==> (!ty' ilist.
               Abs x ty t has_type ty' /\
               (!s s'.
                    MEM (s',s) ilist
                    ==> (?x ty. s = Var x ty /\ s' has_type ty))
               ==> (let ilist' =
                        FILTER (\(s',s). ~(s = Var x ty)) ilist in
                    let t' = VSUBST ilist' t in
                    if EX
                       (\(s',s).
                            VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                       ilist'
                    then let z = VARIANT t' x ty in
                         let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                         Abs z ty (VSUBST ilist'' t)
                    else Abs x ty t') has_type
                   ty') [49]
  proof
    let t be term;
    let x be (char)list;
    let ty be type;
    (!ty ilist.
    t has_type ty /\
    (!s s'. MEM (s',s) ilist ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> VSUBST ilist t has_type ty)
    ==> (!ty' ilist.
    Abs x ty t has_type ty' /\
    (!s s'.
        MEM (s',s) ilist ==> (?x ty. s = Var x ty /\ s' has_type ty))
    ==> (let ilist' = FILTER (\(s',s). ~(s = Var x ty)) ilist in
        let t' = VSUBST ilist' t in
        if EX (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t) ilist'
        then let z = VARIANT t' x ty in
             let ilist'' = CONS (Var z ty,Var x ty) ilist' in
             Abs z ty (VSUBST ilist'' t)
        else Abs x ty t') has_type
       ty') [50]
    proof
      assume !ty ilist.
                 t has_type ty /\
                 (!s s'.
                      MEM (s',s) ilist
                      ==> (?x ty. s = Var x ty /\ s' has_type ty))
                 ==> VSUBST ilist t has_type ty [51];
      !ilist fty.
          Abs x ty t has_type fty /\
          (!s s'.
               MEM (s',s) ilist
               ==> (?x ty. s = Var x ty /\ s' has_type ty))
          ==> (let ilist' = FILTER (\(s',s). ~(s = Var x ty)) ilist in
               let t' = VSUBST ilist' t in
               if EX (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                  ilist'
               then let z = VARIANT t' x ty in
                    let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                    Abs z ty (VSUBST ilist'' t)
               else Abs x ty t') has_type
              fty [52]
      proof
        let ilist be (term#term)list;
        let fty be type;
        (!s s'.
             MEM (s',s) ilist
             ==> (?x ty. s = Var x ty /\ s' has_type ty))
        ==> Abs x ty t has_type fty
        ==> (let ilist' = FILTER (\(s',s). ~(s = Var x ty)) ilist in
             let t' = VSUBST ilist' t in
             if EX (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                ilist'
             then let z = VARIANT t' x ty in
                  let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                  Abs z ty (VSUBST ilist'' t)
             else Abs x ty t') has_type
            fty [53]
        proof
          assume !s s'.
                     MEM (s',s) ilist
                     ==> (?x ty. s = Var x ty /\ s' has_type ty) [54];
          assume Abs x ty t has_type fty [55];
          !ilist'.
              FILTER (\(s',s). ~(s = Var x ty)) ilist = ilist'
              ==> (let t' = VSUBST ilist' t in
                   if EX
                      (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                      ilist'
                   then let z = VARIANT t' x ty in
                        let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                        Abs z ty (VSUBST ilist'' t)
                   else Abs x ty t') has_type
                  fty [56]
          proof
            let ilist' be (term#term)list;
            assume FILTER (\(s',s). ~(s = Var x ty)) ilist = ilist' [57];
            !t'.
                VSUBST ilist' t = t'
                ==> (if EX
                        (\(s',s).
                             VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                        ilist'
                     then let z = VARIANT t' x ty in
                          let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                          Abs z ty (VSUBST ilist'' t)
                     else Abs x ty t') has_type
                    fty [58]
            proof
              let t' be term;
              assume VSUBST ilist' t = t' [59];
              !rty.
                  fty = Fun ty rty /\ t has_type rty
                  ==> (if EX
                          (\(s',s).
                               VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                          ilist'
                       then let z = VARIANT t' x ty in
                            let ilist'' =
                                CONS (Var z ty,Var x ty) ilist' in
                            Abs z ty (VSUBST ilist'' t)
                       else Abs x ty t') has_type
                      fty [60]
              proof
                let rty be type;
                t has_type rty
                ==> (if EX
                        (\(s',s).
                             VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                        ilist'
                     then let z = VARIANT t' x ty in
                          let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                          Abs z ty (VSUBST ilist'' t)
                     else Abs x ty t') has_type
                    Fun ty rty [61]
                proof
                  assume t has_type rty [62];
                  EX (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                  ilist'
                  ==> (let z = VARIANT t' x ty in
                       let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                       Abs z ty (VSUBST ilist'' t)) has_type
                      Fun ty rty [63]
                  proof
                    assume EX
                           (\(s',s).
                                VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                           ilist' [64];
                    !z ilist''.
                        CONS (Var z ty,Var x ty) ilist' = ilist''
                        ==> VARIANT t' x ty = z
                        ==> Abs z ty (VSUBST ilist'' t) has_type
                            Fun ty rty [65]
                    proof
                      let z be (char)list;
                      let ilist'' be (term#term)list;
                      assume CONS (Var z ty,Var x ty) ilist' = ilist'' [66];
                      assume VARIANT t' x ty = z [67];
                      !s s'.
                          s' = Var z ty /\ s = Var x ty \/
                          ~(s = Var x ty) /\ MEM (s',s) ilist
                          ==> (?x ty. s = Var x ty /\ s' has_type ty) [68]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [has_type_RULES]),54,57,59,62,64,67,66;
                      !s s'.
                          s',s = Var z ty,Var x ty \/
                          ~(s = Var x ty) /\ MEM (s',s) ilist
                          ==> (?x ty. s = Var x ty /\ s' has_type ty) [69]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),54,57,59,62,64,67,66,68;
                      !s s'.
                          MEM (s',s)
                          (CONS (Var z ty,Var x ty)
                          (FILTER (\(s',s). ~(s = Var x ty)) ilist))
                          ==> (?x ty. s = Var x ty /\ s' has_type ty) [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MEM; MEM_FILTER]),54,57,59,62,64,67,66,69;
                      !s s'.
                          MEM (s',s) ilist''
                          ==> (?x ty. s = Var x ty /\ s' has_type ty) [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["ilist''"; "ilist'"]),54,57,59,62,64,67,66,70;
                      t has_type rty /\
                      (!s s'.
                           MEM (s',s) ilist''
                           ==> (?x ty. s = Var x ty /\ s' has_type ty)) [72]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),54,57,59,62,64,67,66,71;
                      VSUBST ilist'' t has_type rty [73]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),51,54,57,59,62,64,67,66,72;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (el 4 (CONJUNCTS has_type_RULES))),51,54,57,59,62,64,67,66,73;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),51,54,57,59,62,64,65;
                  ~EX (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                   ilist'
                  ==> Abs x ty t' has_type Fun ty rty [74]
                  proof
                    assume ~EX
                            (\(s',s).
                                 VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                            ilist' [75];
                    !s s'.
                        ~(s = Var x ty) /\ MEM (s',s) ilist
                        ==> (?x ty. s = Var x ty /\ s' has_type ty) [76]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [has_type_RULES]),54,57,59,62,75;
                    !s s'.
                        MEM (s',s)
                        (FILTER (\(s',s). ~(s = Var x ty)) ilist)
                        ==> (?x ty. s = Var x ty /\ s' has_type ty) [77]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [MEM; MEM_FILTER]),54,57,59,62,75,76;
                    !s s'.
                        MEM (s',s) ilist'
                        ==> (?x ty. s = Var x ty /\ s' has_type ty) [78]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXPAND_TAC "ilist'"),54,57,59,62,75,77;
                    t has_type rty /\
                    (!s s'.
                         MEM (s',s) ilist'
                         ==> (?x ty. s = Var x ty /\ s' has_type ty)) [79]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),54,57,59,62,75,78;
                    VSUBST ilist' t has_type rty [80]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),51,54,57,59,62,75,79;
                    t' has_type rty [81]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "t'"),51,54,57,59,62,75,80;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (el 4 (CONJUNCTS has_type_RULES))),51,54,57,59,62,75,81;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),51,54,57,59,62,63,74;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC)),51,54,57,59,61;
              (?rty. fty = Fun ty rty /\ t has_type rty)
              ==> (if EX
                      (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                      ilist'
                   then let z = VARIANT t' x ty in
                        let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                        Abs z ty (VSUBST ilist'' t)
                   else Abs x ty t') has_type
                  fty [82]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "rty:type") MP_TAC)),51,54,57,59,60;
              (?n dty t' rty.
                   x = n /\
                   ty = dty /\
                   t = t' /\
                   fty = Fun dty rty /\
                   t' has_type rty)
              ==> (if EX
                      (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                      ilist'
                   then let z = VARIANT t' x ty in
                        let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                        Abs z ty (VSUBST ilist'' t)
                   else Abs x ty t') has_type
                  fty [83]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),51,54,57,59,82;
              (?n. Abs x ty t = Var n fty) \/
              (?ty'.
                   Abs x ty t = Equal ty' /\
                   fty = Fun ty' (Fun ty' Bool)) \/
              (?ty'.
                   Abs x ty t = Select ty' /\
                   fty = Fun (Fun ty' Bool) ty') \/
              (?s t' dty.
                   Abs x ty t = Comb s t' /\
                   s has_type Fun dty fty /\
                   t' has_type dty) \/
              (?n dty t' rty.
                   Abs x ty t = Abs n dty t' /\
                   fty = Fun dty rty /\
                   t' has_type rty)
              ==> (if EX
                      (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                      ilist'
                   then let z = VARIANT t' x ty in
                        let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                        Abs z ty (VSUBST ilist'' t)
                   else Abs x ty t') has_type
                  fty [84]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [term_DISTINCT; term_INJ; GSYM CONJ_ASSOC]),51,54,57,59,83;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [has_type_CASES]))),51,55,54,57,59,84;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (LET_TAC),51,55,54,57,58;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (LET_TAC),51,55,54,56;
      qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),51,53;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "fty:type"; parse_term "ilist:(term#term)list"]),51,52;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),50;
  !a0 a1 a2.
      (!ty ilist.
           a2 has_type ty /\
           (!s s'.
                MEM (s',s) ilist
                ==> (?x ty. s = Var x ty /\ s' has_type ty))
           ==> VSUBST ilist a2 has_type ty)
      ==> (!ty ilist.
               Abs a0 a1 a2 has_type ty /\
               (!s s'.
                    MEM (s',s) ilist
                    ==> (?x ty. s = Var x ty /\ s' has_type ty))
               ==> (let ilist' =
                        FILTER (\(s',s). ~(s = Var a0 a1)) ilist in
                    let t' = VSUBST ilist' a2 in
                    if EX
                       (\(s',s).
                            VFREE_IN (Var a0 a1) s' /\ VFREE_IN s a2)
                       ilist'
                    then let z = VARIANT t' a0 a1 in
                         let ilist'' = CONS (Var z a1,Var a0 a1) ilist' in
                         Abs z a1 (VSUBST ilist'' a2)
                    else Abs a0 a1 t') has_type
                   ty) [85] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x:string"; parse_term "ty:type"; parse_term "t:term"]),49;
  (!a0 a1 ty ilist.
       Var a0 a1 has_type ty /\
       (!s s'.
            MEM (s',s) ilist
            ==> (?x ty. s = Var x ty /\ s' has_type ty))
       ==> REV_ASSOCD (Var a0 a1) ilist (Var a0 a1) has_type ty) /\
  (!a ty ilist.
       Equal a has_type ty /\
       (!s s'.
            MEM (s',s) ilist
            ==> (?x ty. s = Var x ty /\ s' has_type ty))
       ==> Equal a has_type ty) /\
  (!a ty ilist.
       Select a has_type ty /\
       (!s s'.
            MEM (s',s) ilist
            ==> (?x ty. s = Var x ty /\ s' has_type ty))
       ==> Select a has_type ty) /\
  (!a0 a1.
       (!ty ilist.
            a0 has_type ty /\
            (!s s'.
                 MEM (s',s) ilist
                 ==> (?x ty. s = Var x ty /\ s' has_type ty))
            ==> VSUBST ilist a0 has_type ty) /\
       (!ty ilist.
            a1 has_type ty /\
            (!s s'.
                 MEM (s',s) ilist
                 ==> (?x ty. s = Var x ty /\ s' has_type ty))
            ==> VSUBST ilist a1 has_type ty)
       ==> (!ty ilist.
                Comb a0 a1 has_type ty /\
                (!s s'.
                     MEM (s',s) ilist
                     ==> (?x ty. s = Var x ty /\ s' has_type ty))
                ==> Comb (VSUBST ilist a0) (VSUBST ilist a1) has_type
                    ty)) /\
  (!a0 a1 a2.
       (!ty ilist.
            a2 has_type ty /\
            (!s s'.
                 MEM (s',s) ilist
                 ==> (?x ty. s = Var x ty /\ s' has_type ty))
            ==> VSUBST ilist a2 has_type ty)
       ==> (!ty ilist.
                Abs a0 a1 a2 has_type ty /\
                (!s s'.
                     MEM (s',s) ilist
                     ==> (?x ty. s = Var x ty /\ s' has_type ty))
                ==> (let ilist' =
                         FILTER (\(s',s). ~(s = Var a0 a1)) ilist in
                     let t' = VSUBST ilist' a2 in
                     if EX
                        (\(s',s).
                             VFREE_IN (Var a0 a1) s' /\ VFREE_IN s a2)
                        ilist'
                     then let z = VARIANT t' a0 a1 in
                          let ilist'' =
                              CONS (Var z a1,Var a0 a1) ilist' in
                          Abs z a1 (VSUBST ilist'' a2)
                     else Abs a0 a1 t') has_type
                    ty)) [86]
    by MIZ3_HOL_BRANCHES [] 5 (REPEAT CONJ_TAC),27,28,29,48,85;
  (!a0 a1 ty ilist.
       Var a0 a1 has_type ty /\
       (!s s'.
            MEM (s',s) ilist
            ==> (?x ty. s = Var x ty /\ s' has_type ty))
       ==> VSUBST ilist (Var a0 a1) has_type ty) /\
  (!a ty ilist.
       Equal a has_type ty /\
       (!s s'.
            MEM (s',s) ilist
            ==> (?x ty. s = Var x ty /\ s' has_type ty))
       ==> VSUBST ilist (Equal a) has_type ty) /\
  (!a ty ilist.
       Select a has_type ty /\
       (!s s'.
            MEM (s',s) ilist
            ==> (?x ty. s = Var x ty /\ s' has_type ty))
       ==> VSUBST ilist (Select a) has_type ty) /\
  (!a0 a1.
       (!ty ilist.
            a0 has_type ty /\
            (!s s'.
                 MEM (s',s) ilist
                 ==> (?x ty. s = Var x ty /\ s' has_type ty))
            ==> VSUBST ilist a0 has_type ty) /\
       (!ty ilist.
            a1 has_type ty /\
            (!s s'.
                 MEM (s',s) ilist
                 ==> (?x ty. s = Var x ty /\ s' has_type ty))
            ==> VSUBST ilist a1 has_type ty)
       ==> (!ty ilist.
                Comb a0 a1 has_type ty /\
                (!s s'.
                     MEM (s',s) ilist
                     ==> (?x ty. s = Var x ty /\ s' has_type ty))
                ==> VSUBST ilist (Comb a0 a1) has_type ty)) /\
  (!a0 a1 a2.
       (!ty ilist.
            a2 has_type ty /\
            (!s s'.
                 MEM (s',s) ilist
                 ==> (?x ty. s = Var x ty /\ s' has_type ty))
            ==> VSUBST ilist a2 has_type ty)
       ==> (!ty ilist.
                Abs a0 a1 a2 has_type ty /\
                (!s s'.
                     MEM (s',s) ilist
                     ==> (?x ty. s = Var x ty /\ s' has_type ty))
                ==> VSUBST ilist (Abs a0 a1 a2) has_type ty)) [87]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [VSUBST]),86;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),87;
|miz}));;

let VSUBST_WELLTYPED = Miz3_inline.prove
 (`!tm ty ilist.
        welltyped tm /\
        (!s s'. MEM (s',s) ilist ==> ?x ty. (s = Var x ty) /\ s' has_type ty)
        ==> welltyped (VSUBST ilist tm)`,
  ("@binding:Model/syntax.ml:425:4:VSUBST_WELLTYPED:0", {miz|!tm (ty:?175582) ilist. (welltyped tm /\
(forall s s'.
     MEM (s',s) ilist ==> (exists x ty. s = Var x ty /\ s' has_type ty))
==> welltyped (VSUBST ilist tm)) by MESON_TAC [VSUBST_HAS_TYPE; welltyped];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Right set of free variables.                                              *)
(* ------------------------------------------------------------------------- *)

let REV_ASSOCD_FILTER = Miz3_inline.prove
 (`!l:(B#A)list a b d.
        REV_ASSOCD a (FILTER (\(y,x). P x) l) b =
            if P a then REV_ASSOCD a l b else b`,
  ("@binding:Model/syntax.ml:436:4:REV_ASSOCD_FILTER:0", {miz|parameter P be A->bool;
!l a (b :B) (d :?175650).
    REV_ASSOCD a (FILTER (\(y,x). P x) l) (b :B) =
    (if P a then REV_ASSOCD a l (b :B) else (b :B)) [1]
proof
  (!(y :B).
   !x l.
       (!a b.
            REV_ASSOCD a (FILTER (\(y,x). P x) l) b =
            (if P a then REV_ASSOCD a l b else b))
       ==> (!a b.
                REV_ASSOCD a
                (if P x
                 then CONS (y,x) (FILTER (\(y,x). P x) l)
                 else FILTER (\(y,x). P x) l)
                b =
                (if P a then REV_ASSOCD a (CONS (y,x) l) b else b))) [2]
  proof
    let y be B;
    let x be A;
    let l be (B#A)list;
    !a b.
    (!a b.
    REV_ASSOCD a (FILTER (\(y,x). P x) l) b =
    (if P a then REV_ASSOCD a l b else b))
    ==> REV_ASSOCD a
    (if P x
     then CONS (y,x) (FILTER (\(y,x). P x) l)
     else FILTER (\(y,x). P x) l)
    b =
    (if P a then REV_ASSOCD a (CONS (y,x) l) b else b) [3]
    proof
      let a be A;
      let b be B;
      assume !a b.
                 REV_ASSOCD a (FILTER (\(y,x). P x) l) b =
                 (if P a then REV_ASSOCD a l b else b) [4];
      P x
      ==> REV_ASSOCD a
          (if P x
           then CONS (y,x) (FILTER (\(y,x). P x) l)
           else FILTER (\(y,x). P x) l)
          b =
          (if P a then if x = a then y else REV_ASSOCD a l b else b) [5]
      proof
        assume P x [6];
        (if x = a then y else if P a then REV_ASSOCD a l b else b) =
        (if P a then if x = a then y else REV_ASSOCD a l b else b) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,6;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REV_ASSOCD]),4,6,7;
      ~P x
      ==> REV_ASSOCD a
          (if P x
           then CONS (y,x) (FILTER (\(y,x). P x) l)
           else FILTER (\(y,x). P x) l)
          b =
          (if P a then if x = a then y else REV_ASSOCD a l b else b) [8]
      proof
        assume ~P x [9];
        (if P a then REV_ASSOCD a l b else b) =
        (if P a then if x = a then y else REV_ASSOCD a l b else b) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REV_ASSOCD]),4,9,10;
      REV_ASSOCD a
      (if P x
       then CONS (y,x) (FILTER (\(y,x). P x) l)
       else FILTER (\(y,x). P x) l)
      b =
      (if P a then if x = a then y else REV_ASSOCD a l b else b) [11]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(P:A->bool) x")),4,5,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REV_ASSOCD]),4,11;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
  !p1 p2 a1.
      (!a b.
           REV_ASSOCD a (FILTER (\((y :B),x). P x) a1) b =
           (if P a then REV_ASSOCD a a1 b else b))
      ==> (!a b.
               REV_ASSOCD a
               (if P p2
                then CONS (p1,p2) (FILTER (\((y :B),x). P x) a1)
                else FILTER (\((y :B),x). P x) a1)
               b =
               (if P a then REV_ASSOCD a (CONS (p1,p2) a1) b else b)) [12] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "y:B"; parse_term "x:A"; parse_term "l:(B#A)list"]),2;
  !a0 a1.
      (!a b.
           REV_ASSOCD a (FILTER (\((y :B),x). P x) a1) b =
           (if P a then REV_ASSOCD a a1 b else b))
      ==> (!a b.
               REV_ASSOCD a
               (if (\((y :B),x). P x) a0
                then CONS a0 (FILTER (\((y :B),x). P x) a1)
                else FILTER (\((y :B),x). P x) a1)
               b =
               (if P a then REV_ASSOCD a (CONS a0 a1) b else b)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM]),12;
  (!a (b :B) (d :?175650).
       REV_ASSOCD a (FILTER (\(y,x). P x) []) (b :B) =
       (if P a then REV_ASSOCD a [] (b :B) else (b :B))) /\
  (!a0 a1.
       (!a (b :B) (d :?175650).
            REV_ASSOCD a (FILTER (\(y,x). P x) a1) (b :B) =
            (if P a then REV_ASSOCD a a1 (b :B) else (b :B)))
       ==> (!a (b :B) (d :?175650).
                REV_ASSOCD a (FILTER (\(y,x). P x) (CONS a0 a1)) (b :B) =
                (if P a
                 then REV_ASSOCD a (CONS a0 a1) (b :B)
                 else (b :B)))) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REV_ASSOCD; FILTER; COND_ID]),13;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC list_INDUCT),14;
|miz}));;

let VFREE_IN_VSUBST = Miz3_inline.prove
 (`!tm u uty ilist.
      VFREE_IN (Var u uty) (VSUBST ilist tm) <=>
        ?y ty. VFREE_IN (Var y ty) tm /\
               VFREE_IN (Var u uty) (REV_ASSOCD (Var y ty) ilist (Var y ty))`,
  ("@binding:Model/syntax.ml:448:4:VFREE_IN_VSUBST:0", {miz|!tm u uty ilist.
    VFREE_IN (Var u uty) (VSUBST ilist tm) =
    (?y ty.
         VFREE_IN (Var y ty) tm /\
         VFREE_IN (Var u uty) (REV_ASSOCD (Var y ty) ilist (Var y ty))) [1]
proof
  !a0 a1 u uty ilist.
      VFREE_IN (Var u uty) (REV_ASSOCD (Var a0 a1) ilist (Var a0 a1)) =
      (?y ty.
           Var a0 a1 = Var y ty /\
           VFREE_IN (Var u uty)
           (REV_ASSOCD (Var y ty) ilist (Var y ty))) [2]
    by MESON_TAC [term_INJ];
  !a0 a1 u uty ilist.
      (!u uty ilist.
           VFREE_IN (Var u uty) (VSUBST ilist a1) =
           (?y ty.
                VFREE_IN (Var y ty) a1 /\
                VFREE_IN (Var u uty)
                (REV_ASSOCD (Var y ty) ilist (Var y ty))))
      ==> (!u uty ilist.
               VFREE_IN (Var u uty) (VSUBST ilist a0) =
               (?y ty.
                    VFREE_IN (Var y ty) a0 /\
                    VFREE_IN (Var u uty)
                    (REV_ASSOCD (Var y ty) ilist (Var y ty))))
      ==> (VFREE_IN (Var u uty) (VSUBST ilist a0) \/
           VFREE_IN (Var u uty) (VSUBST ilist a1)) =
          (?y ty.
               (VFREE_IN (Var y ty) a0 \/ VFREE_IN (Var y ty) a1) /\
               VFREE_IN (Var u uty)
               (REV_ASSOCD (Var y ty) ilist (Var y ty))) [3]
  proof
    let a0 a1 be term;
    let u be (char)list;
    let uty be type;
    let ilist be (term#term)list;
    assume !u uty ilist.
               VFREE_IN (Var u uty) (VSUBST ilist a1) =
               (?y ty.
                    VFREE_IN (Var y ty) a1 /\
                    VFREE_IN (Var u uty)
                    (REV_ASSOCD (Var y ty) ilist (Var y ty))) [4];
    assume !u uty ilist.
               VFREE_IN (Var u uty) (VSUBST ilist a0) =
               (?y ty.
                    VFREE_IN (Var y ty) a0 /\
                    VFREE_IN (Var u uty)
                    (REV_ASSOCD (Var y ty) ilist (Var y ty))) [5];
    ((?y ty.
    VFREE_IN (Var y ty) a0 /\
    VFREE_IN (Var u uty) (REV_ASSOCD (Var y ty) ilist (Var y ty))) \/
    (?y ty.
    VFREE_IN (Var y ty) a1 /\
    VFREE_IN (Var u uty) (REV_ASSOCD (Var y ty) ilist (Var y ty)))) =
    (?y ty.
    (VFREE_IN (Var y ty) a0 \/ VFREE_IN (Var y ty) a1) /\
    VFREE_IN (Var u uty) (REV_ASSOCD (Var y ty) ilist (Var y ty))) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),5,4;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,4,6;
  !a0 a1.
      (!u uty ilist.
           VFREE_IN (Var u uty) (VSUBST ilist a0) =
           (?y ty.
                VFREE_IN (Var y ty) a0 /\
                VFREE_IN (Var u uty)
                (REV_ASSOCD (Var y ty) ilist (Var y ty)))) /\
      (!u uty ilist.
           VFREE_IN (Var u uty) (VSUBST ilist a1) =
           (?y ty.
                VFREE_IN (Var y ty) a1 /\
                VFREE_IN (Var u uty)
                (REV_ASSOCD (Var y ty) ilist (Var y ty))))
      ==> (!u uty ilist.
               (VFREE_IN (Var u uty) (VSUBST ilist a0) \/
                VFREE_IN (Var u uty) (VSUBST ilist a1)) =
               (?y ty.
                    (VFREE_IN (Var y ty) a0 \/ VFREE_IN (Var y ty) a1) /\
                    VFREE_IN (Var u uty)
                    (REV_ASSOCD (Var y ty) ilist (Var y ty)))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
  !x ty t.
      (!u uty ilist.
           VFREE_IN (Var u uty) (VSUBST ilist t) =
           (?y ty.
                VFREE_IN (Var y ty) t /\
                VFREE_IN (Var u uty)
                (REV_ASSOCD (Var y ty) ilist (Var y ty))))
      ==> (!u uty ilist.
               VFREE_IN (Var u uty)
               (let ilist' = FILTER (\(s',s). ~(s = Var x ty)) ilist in
                let t' = VSUBST ilist' t in
                if EX (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                   ilist'
                then let z = VARIANT t' x ty in
                     let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                     Abs z ty (VSUBST ilist'' t)
                else Abs x ty t') =
               (?y ty'.
                    (~(Var x ty = Var y ty') /\ VFREE_IN (Var y ty') t) /\
                    VFREE_IN (Var u uty)
                    (REV_ASSOCD (Var y ty') ilist (Var y ty')))) [8]
  proof
    let x be (char)list;
    let ty be type;
    let t be term;
    (!u uty ilist.
    VFREE_IN (Var u uty) (VSUBST ilist t) =
    (?y ty.
    VFREE_IN (Var y ty) t /\
    VFREE_IN (Var u uty) (REV_ASSOCD (Var y ty) ilist (Var y ty))))
    ==> (!u uty ilist.
    VFREE_IN (Var u uty)
    (let ilist' = FILTER (\(s',s). ~(s = Var x ty)) ilist in
    let t' = VSUBST ilist' t in
    if EX (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t) ilist'
     then let z = VARIANT t' x ty in
         let ilist'' = CONS (Var z ty,Var x ty) ilist' in
         Abs z ty (VSUBST ilist'' t)
     else Abs x ty t') =
    (?y ty'.
        (~(Var x ty = Var y ty') /\ VFREE_IN (Var y ty') t) /\
        VFREE_IN (Var u uty) (REV_ASSOCD (Var y ty') ilist (Var y ty')))) [9]
    proof
      assume !u uty ilist.
                 VFREE_IN (Var u uty) (VSUBST ilist t) =
                 (?y ty.
                      VFREE_IN (Var y ty) t /\
                      VFREE_IN (Var u uty)
                      (REV_ASSOCD (Var y ty) ilist (Var y ty))) [10];
      !u uty ilist.
          VFREE_IN (Var u uty)
          (let ilist' = FILTER (\(s',s). ~(s = Var x ty)) ilist in
           let t' = VSUBST ilist' t in
           if EX (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
              ilist'
           then let z = VARIANT t' x ty in
                let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                Abs z ty (VSUBST ilist'' t)
           else Abs x ty t') =
          (?y ty'.
               (~(Var x ty = Var y ty') /\ VFREE_IN (Var y ty') t) /\
               VFREE_IN (Var u uty)
               (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [11]
      proof
        let u be (char)list;
        let uty be type;
        let ilist be (term#term)list;
        !ilist'.
            FILTER (\(s',s). ~(s = Var x ty)) ilist = ilist'
            ==> VFREE_IN (Var u uty)
                (let t' = VSUBST ilist' t in
                 if EX
                    (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                    ilist'
                 then let z = VARIANT t' x ty in
                      let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                      Abs z ty (VSUBST ilist'' t)
                 else Abs x ty t') =
                (?y ty'.
                     (~(Var x ty = Var y ty') /\
                      VFREE_IN (Var y ty') t) /\
                     VFREE_IN (Var u uty)
                     (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [12]
        proof
          let ilist' be (term#term)list;
          assume FILTER (\(s',s). ~(s = Var x ty)) ilist = ilist' [13];
          !t'.
              VSUBST ilist' t = t'
              ==> VFREE_IN (Var u uty)
                  (if EX
                      (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                      ilist'
                   then let z = VARIANT t' x ty in
                        let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                        Abs z ty (VSUBST ilist'' t)
                   else Abs x ty t') =
                  (?y ty'.
                       (~(Var x ty = Var y ty') /\
                        VFREE_IN (Var y ty') t) /\
                       VFREE_IN (Var u uty)
                       (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [14]
          proof
            let t' be term;
            assume VSUBST ilist' t = t' [15];
            EX (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t) ilist'
            ==> VFREE_IN (Var u uty)
                (let z = VARIANT t' x ty in
                 let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                 Abs z ty (VSUBST ilist'' t)) =
                (?y ty'.
                     (~(Var x ty = Var y ty') /\
                      VFREE_IN (Var y ty') t) /\
                     VFREE_IN (Var u uty)
                     (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [16]
            proof
              assume EX
                     (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                     ilist' [17];
              !z ilist''.
                  CONS (Var z ty,Var x ty) ilist' = ilist''
                  ==> VARIANT t' x ty = z
                  ==> VFREE_IN (Var u uty)
                      (Abs z ty (VSUBST ilist'' t)) =
                      (?y ty'.
                           (~(Var x ty = Var y ty') /\
                            VFREE_IN (Var y ty') t) /\
                           VFREE_IN (Var u uty)
                           (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [18]
              proof
                let z be (char)list;
                let ilist'' be (term#term)list;
                assume CONS (Var z ty,Var x ty) ilist' = ilist'' [19];
                assume VARIANT t' x ty = z [20];
                ~(?y ty'.
                      VFREE_IN (Var y ty') t /\
                      VFREE_IN (Var z ty)
                      (if ~(Var y ty' = Var x ty)
                       then REV_ASSOCD (Var y ty') ilist (Var y ty')
                       else Var y ty'))
                ==> ~(?y ty'.
                          (~(Var x ty = Var y ty') /\
                           VFREE_IN (Var y ty') t) /\
                          VFREE_IN (Var z ty)
                          (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [21]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC []),10,13,15,17,20,19;
                ~(?y ty'.
                      VFREE_IN (Var y ty') t /\
                      VFREE_IN (Var z ty)
                      (REV_ASSOCD (Var y ty')
                       (FILTER (\(s',s). ~(s = Var x ty)) ilist)
                      (Var y ty')))
                ==> ~(?y ty'.
                          (~(Var x ty = Var y ty') /\
                           VFREE_IN (Var y ty') t) /\
                          VFREE_IN (Var z ty)
                          (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REV_ASSOCD_FILTER]),10,13,15,17,20,19,21;
                ~(?y ty'.
                      VFREE_IN (Var y ty') t /\
                      VFREE_IN (Var z ty)
                      (REV_ASSOCD (Var y ty') ilist' (Var y ty')))
                ==> ~(?y ty'.
                          (~(Var x ty = Var y ty') /\
                           VFREE_IN (Var y ty') t) /\
                          VFREE_IN (Var z ty)
                          (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "ilist'"),10,13,15,17,20,19,22;
                ~VFREE_IN (Var (VARIANT (VSUBST ilist' t) x ty) ty)
                 (VSUBST ilist' t)
                ==> ~(?y ty'.
                          (~(Var x ty = Var y ty') /\
                           VFREE_IN (Var y ty') t) /\
                          VFREE_IN (Var z ty)
                          (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [24]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,13,15,17,20,19,23;
                ~(?y ty'.
                      (~(Var x ty = Var y ty') /\
                       VFREE_IN (Var y ty') t) /\
                      VFREE_IN (Var z ty)
                      (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [25] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "VSUBST ilist' t";
     parse_term "x:string";
     parse_term "ty:type"] VARIANT)),10,13,15,17,20,19,24;
                ~(?y ty'.
                      ~(~(Var x ty = Var y ty')
                        ==> ~VFREE_IN (Var y ty') t) /\
                      VFREE_IN (Var z ty)
                      (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),10,13,15,17,20,19,25;
                z = u /\ ty = uty
                ==> ~(?y ty'.
                          ~(~(Var x ty = Var y ty')
                            ==> ~VFREE_IN (Var y ty') t) /\
                          VFREE_IN (Var u uty)
                          (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN ((o) SUBST_ALL_TAC SYM))),10,13,15,17,20,19,26;
                Var z ty = Var u uty
                ==> ~(?y ty'.
                          ~(~(Var x ty = Var y ty')
                            ==> ~VFREE_IN (Var y ty') t) /\
                          VFREE_IN (Var u uty)
                          (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [term_INJ]),10,13,15,17,20,19,27;
                (Var z ty = Var u uty
                 ==> ~(?y ty'.
                           ~(~(Var x ty = Var y ty')
                             ==> ~VFREE_IN (Var y ty') t) /\
                           VFREE_IN (Var u uty)
                           (REV_ASSOCD (Var y ty') ilist (Var y ty')))) /\
                (~(Var z ty = Var u uty)
                 ==> (?y ty'.
                          VFREE_IN (Var y ty') t /\
                          ~(Var x ty = Var y ty') /\
                          VFREE_IN (Var u uty)
                          (REV_ASSOCD (Var y ty') ilist (Var y ty'))) =
                     (?y ty'.
                          ~(~(Var x ty = Var y ty')
                            ==> ~VFREE_IN (Var y ty') t) /\
                          VFREE_IN (Var u uty)
                          (REV_ASSOCD (Var y ty') ilist (Var y ty')))) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (thenl_ CONJ_TAC [ALL_TAC; MESON_TAC []]),10,13,15,17,20,19,28;
                ~(~(Var z ty = Var u uty)
                  ==> ~(?y ty'.
                            VFREE_IN (Var y ty') t /\
                            ~(Var x ty = Var y ty') /\
                            VFREE_IN (Var u uty)
                            (REV_ASSOCD (Var y ty') ilist (Var y ty')))) =
                (?y ty'.
                     ~(~(Var x ty = Var y ty')
                       ==> ~VFREE_IN (Var y ty') t) /\
                     VFREE_IN (Var u uty)
                     (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term "(a ==> ~c) /\\ (~a ==> (b <=> c)) ==> (~(~a ==> ~b) <=> c)"))),10,13,15,17,20,19,29;
                ~(~(Var z ty = Var u uty)
                  ==> ~(?y ty'.
                            VFREE_IN (Var y ty') t /\
                            (if Var x ty = Var y ty'
                             then Var z ty = Var u uty
                             else VFREE_IN (Var u uty)
                                  (REV_ASSOCD (Var y ty') ilist
                                  (Var y ty'))))) =
                (?y ty'.
                     ~(~(Var x ty = Var y ty')
                       ==> ~VFREE_IN (Var y ty') t) /\
                     VFREE_IN (Var u uty)
                     (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [TAUT (parse_term "(if b then F else c) <=> ~b /\\ c")]),10,13,15,17,20,19,30;
                (~(Var z ty = Var u uty) /\
                 (?y ty'.
                      VFREE_IN (Var y ty') t /\
                      (if Var x ty = Var y ty'
                       then Var z ty = Var u uty
                       else VFREE_IN (Var u uty)
                            (REV_ASSOCD (Var y ty') ilist (Var y ty'))))) =
                (?y ty'.
                     (~(Var x ty = Var y ty') /\
                      VFREE_IN (Var y ty') t) /\
                     VFREE_IN (Var u uty)
                     (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "~a /\\ b <=> ~(~a ==> ~b)")]),10,13,15,17,20,19,31;
                (~(Var z ty = Var u uty) /\
                 (?y ty'.
                      VFREE_IN (Var y ty') t /\
                      (if Var x ty = Var y ty'
                       then VFREE_IN (Var u uty) (Var z ty)
                       else VFREE_IN (Var u uty)
                            (REV_ASSOCD (Var y ty') ilist (Var y ty'))))) =
                (?y ty'.
                     (~(Var x ty = Var y ty') /\
                      VFREE_IN (Var y ty') t) /\
                     VFREE_IN (Var u uty)
                     (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VFREE_IN]),10,13,15,17,20,19,32;
                (~(Var z ty = Var u uty) /\
                 (?y ty'.
                      VFREE_IN (Var y ty') t /\
                      VFREE_IN (Var u uty)
                      (if Var x ty = Var y ty'
                       then Var z ty
                       else REV_ASSOCD (Var y ty') ilist (Var y ty')))) =
                (?y ty'.
                     (~(Var x ty = Var y ty') /\
                      VFREE_IN (Var y ty') t) /\
                     VFREE_IN (Var u uty)
                     (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),10,13,15,17,20,19,33;
                (~(Var z ty = Var u uty) /\
                 (?y ty'.
                      VFREE_IN (Var y ty') t /\
                      VFREE_IN (Var u uty)
                      (REV_ASSOCD (Var y ty')
                       (CONS (Var z ty,Var x ty)
                       (FILTER (\(s',s). ~(s = Var x ty)) ilist))
                      (Var y ty')))) =
                (?y ty'.
                     (~(Var x ty = Var y ty') /\
                      VFREE_IN (Var y ty') t) /\
                     VFREE_IN (Var u uty)
                     (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REV_ASSOCD; REV_ASSOCD_FILTER]),10,13,15,17,20,19,34;
                (~(Var z ty = Var u uty) /\
                 (?y ty.
                      VFREE_IN (Var y ty) t /\
                      VFREE_IN (Var u uty)
                      (REV_ASSOCD (Var y ty) ilist'' (Var y ty)))) =
                (?y ty'.
                     (~(Var x ty = Var y ty') /\
                      VFREE_IN (Var y ty') t) /\
                     VFREE_IN (Var u uty)
                     (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["ilist''"; "ilist'"]),10,13,15,17,20,19,35;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VFREE_IN]),10,13,15,17,20,19,36;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT LET_TAC),10,13,15,17,18;
            ~EX (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
             ilist'
            ==> VFREE_IN (Var u uty) (Abs x ty t') =
                (?y ty'.
                     (~(Var x ty = Var y ty') /\
                      VFREE_IN (Var y ty') t) /\
                     VFREE_IN (Var u uty)
                     (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [37]
            proof
              assume ~EX
                      (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                      ilist' [38];
              ~(?y ty'.
                    (~(Var x ty = Var y ty') /\ VFREE_IN (Var y ty') t) /\
                    Var y ty' = Var x ty) /\
              (!p1 p2 a1.
                   (ALL
                    (\x'.
                         ~(\(s',s).
                               VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                          x')
                    (FILTER (\(s',s). ~(s = Var x ty)) a1)
                    ==> ~(?y ty'.
                              (~(Var x ty = Var y ty') /\
                               VFREE_IN (Var y ty') t) /\
                              VFREE_IN (Var x ty)
                              (REV_ASSOCD (Var y ty') a1 (Var y ty'))))
                   ==> (if ~(p2 = Var x ty)
                        then ~(VFREE_IN (Var x ty) p1 /\ VFREE_IN p2 t) /\
                             ALL
                             (\x'.
                                  ~(\(s',s).
                                        VFREE_IN (Var x ty) s' /\
                                        VFREE_IN s t)
                                   x')
                             (FILTER (\(s',s). ~(s = Var x ty)) a1)
                        else ALL
                             (\x'.
                                  ~(\(s',s).
                                        VFREE_IN (Var x ty) s' /\
                                        VFREE_IN s t)
                                   x')
                             (FILTER (\(s',s). ~(s = Var x ty)) a1))
                   ==> ~(?y ty'.
                             (~(Var x ty = Var y ty') /\
                              VFREE_IN (Var y ty') t) /\
                             (if p2 = Var y ty'
                              then VFREE_IN (Var x ty) p1
                              else VFREE_IN (Var x ty)
                                   (REV_ASSOCD (Var y ty') a1
                                   (Var y ty'))))) [39]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),10,13,15;
              (ALL
               (\x'.
                    ~(\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                     x')
               []
               ==> ~(?y ty'.
                         (~(Var x ty = Var y ty') /\
                          VFREE_IN (Var y ty') t) /\
                         Var y ty' = Var x ty)) /\
              (!p1 p2 a1.
                   (ALL
                    (\x'.
                         ~(\(s',s).
                               VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                          x')
                    (FILTER (\(s',s). ~(s = Var x ty)) a1)
                    ==> ~(?y ty'.
                              (~(Var x ty = Var y ty') /\
                               VFREE_IN (Var y ty') t) /\
                              VFREE_IN (Var x ty)
                              (REV_ASSOCD (Var y ty') a1 (Var y ty'))))
                   ==> (if ~(p2 = Var x ty)
                        then ALL
                             (\x'.
                                  ~(\(s',s).
                                        VFREE_IN (Var x ty) s' /\
                                        VFREE_IN s t)
                                   x')
                             (CONS (p1,p2)
                             (FILTER (\(s',s). ~(s = Var x ty)) a1))
                        else ALL
                             (\x'.
                                  ~(\(s',s).
                                        VFREE_IN (Var x ty) s' /\
                                        VFREE_IN s t)
                                   x')
                             (FILTER (\(s',s). ~(s = Var x ty)) a1))
                   ==> ~(?y ty'.
                             (~(Var x ty = Var y ty') /\
                              VFREE_IN (Var y ty') t) /\
                             (if p2 = Var y ty'
                              then VFREE_IN (Var x ty) p1
                              else VFREE_IN (Var x ty)
                                   (REV_ASSOCD (Var y ty') a1
                                   (Var y ty'))))) [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ALL]),10,13,15,39;
              (ALL
               (\x'.
                    ~(\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                     x')
               []
               ==> ~(?y ty'.
                         (~(Var x ty = Var y ty') /\
                          VFREE_IN (Var y ty') t) /\
                         Var y ty' = Var x ty)) /\
              (!p1 p2 a1.
                   (ALL
                    (\x'.
                         ~(\(s',s).
                               VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                          x')
                    (FILTER (\(s',s). ~(s = Var x ty)) a1)
                    ==> ~(?y ty'.
                              (~(Var x ty = Var y ty') /\
                               VFREE_IN (Var y ty') t) /\
                              VFREE_IN (Var x ty)
                              (REV_ASSOCD (Var y ty') a1 (Var y ty'))))
                   ==> ALL
                       (\x'.
                            ~(\(s',s).
                                  VFREE_IN (Var x ty) s' /\
                                  VFREE_IN s t)
                             x')
                       (if ~(p2 = Var x ty)
                        then CONS (p1,p2)
                             (FILTER (\(s',s). ~(s = Var x ty)) a1)
                        else FILTER (\(s',s). ~(s = Var x ty)) a1)
                   ==> ~(?y ty'.
                             (~(Var x ty = Var y ty') /\
                              VFREE_IN (Var y ty') t) /\
                             VFREE_IN (Var x ty)
                             (if p2 = Var y ty'
                              then p1
                              else REV_ASSOCD (Var y ty') a1
                                   (Var y ty')))) [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),10,13,15,40;
              (ALL
               (\x'.
                    ~(\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                     x')
               (FILTER (\(s',s). ~(s = Var x ty)) [])
               ==> ~(?y ty'.
                         (~(Var x ty = Var y ty') /\
                          VFREE_IN (Var y ty') t) /\
                         Var y ty' = Var x ty)) /\
              (!a0 a1.
                   (ALL
                    (\x'.
                         ~(\(s',s).
                               VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                          x')
                    (FILTER (\(s',s). ~(s = Var x ty)) a1)
                    ==> ~(?y ty'.
                              (~(Var x ty = Var y ty') /\
                               VFREE_IN (Var y ty') t) /\
                              VFREE_IN (Var x ty)
                              (REV_ASSOCD (Var y ty') a1 (Var y ty'))))
                   ==> ALL
                       (\x'.
                            ~(\(s',s).
                                  VFREE_IN (Var x ty) s' /\
                                  VFREE_IN s t)
                             x')
                       (FILTER (\(s',s). ~(s = Var x ty)) (CONS a0 a1))
                   ==> ~(?y ty'.
                             (~(Var x ty = Var y ty') /\
                              VFREE_IN (Var y ty') t) /\
                             VFREE_IN (Var x ty)
                             (REV_ASSOCD (Var y ty') (CONS a0 a1)
                             (Var y ty')))) [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REV_ASSOCD; FILTER; FORALL_PAIR_THM]),10,13,15,41;
              (ALL
               (\x'.
                    ~(\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                     x')
               (FILTER (\(s',s). ~(s = Var x ty)) [])
               ==> ~(?y ty'.
                         (~(Var x ty = Var y ty') /\
                          VFREE_IN (Var y ty') t) /\
                         VFREE_IN (Var x ty)
                         (REV_ASSOCD (Var y ty') [] (Var y ty')))) /\
              (!a0 a1.
                   (ALL
                    (\x'.
                         ~(\(s',s).
                               VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                          x')
                    (FILTER (\(s',s). ~(s = Var x ty)) a1)
                    ==> ~(?y ty'.
                              (~(Var x ty = Var y ty') /\
                               VFREE_IN (Var y ty') t) /\
                              VFREE_IN (Var x ty)
                              (REV_ASSOCD (Var y ty') a1 (Var y ty'))))
                   ==> ALL
                       (\x'.
                            ~(\(s',s).
                                  VFREE_IN (Var x ty) s' /\
                                  VFREE_IN s t)
                             x')
                       (FILTER (\(s',s). ~(s = Var x ty)) (CONS a0 a1))
                   ==> ~(?y ty'.
                             (~(Var x ty = Var y ty') /\
                              VFREE_IN (Var y ty') t) /\
                             VFREE_IN (Var x ty)
                             (REV_ASSOCD (Var y ty') (CONS a0 a1)
                             (Var y ty')))) [43]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ALL; REV_ASSOCD; VFREE_IN]),10,13,15,42;
              !l.
                  ALL
                  (\x'.
                       ~(\(s',s).
                             VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                        x')
                  (FILTER (\(s',s). ~(s = Var x ty)) l)
                  ==> ~(?y ty'.
                            (~(Var x ty = Var y ty') /\
                             VFREE_IN (Var y ty') t) /\
                            VFREE_IN (Var x ty)
                            (REV_ASSOCD (Var y ty') l (Var y ty'))) [44]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC list_INDUCT),10,13,15,43;
              ALL
              (\x'.
                   ~(\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                    x')
              (FILTER (\(s',s). ~(s = Var x ty)) ilist)
              ==> ~(?y ty'.
                        (~(Var x ty = Var y ty') /\
                         VFREE_IN (Var y ty') t) /\
                        VFREE_IN (Var x ty)
                        (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [45]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC
  ((parse_term "ilist:(term#term)list"), (parse_term "l:(term#term)list"))),10,13,15,44;
              ALL
              (\x'.
                   ~(\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                    x')
              ilist'
              ==> ~(?y ty'.
                        (~(Var x ty = Var y ty') /\
                         VFREE_IN (Var y ty') t) /\
                        VFREE_IN (Var x ty)
                        (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXPAND_TAC "ilist'"),10,13,15,45;
              ~(?y ty'.
                    (~(Var x ty = Var y ty') /\ VFREE_IN (Var y ty') t) /\
                    VFREE_IN (Var x ty)
                    (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [47]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_EX]))),10,13,15,38,46;
              ~(?y ty'.
                    ~(~(Var x ty = Var y ty')
                      ==> ~VFREE_IN (Var y ty') t) /\
                    VFREE_IN (Var x ty)
                    (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),10,13,15,38,47;
              x = u /\ ty = uty
              ==> ~(?y ty'.
                        ~(~(Var x ty = Var y ty')
                          ==> ~VFREE_IN (Var y ty') t) /\
                        VFREE_IN (Var u uty)
                        (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [49]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN ((o) SUBST_ALL_TAC SYM))),10,13,15,38,48;
              Var x ty = Var u uty
              ==> ~(?y ty'.
                        ~(~(Var x ty = Var y ty')
                          ==> ~VFREE_IN (Var y ty') t) /\
                        VFREE_IN (Var u uty)
                        (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [term_INJ]),10,13,15,38,49;
              (Var x ty = Var u uty
               ==> ~(?y ty'.
                         ~(~(Var x ty = Var y ty')
                           ==> ~VFREE_IN (Var y ty') t) /\
                         VFREE_IN (Var u uty)
                         (REV_ASSOCD (Var y ty') ilist (Var y ty')))) /\
              (~(Var x ty = Var u uty)
               ==> (?y ty'.
                        VFREE_IN (Var y ty') t /\
                        ~(Var y ty' = Var x ty) /\
                        VFREE_IN (Var u uty)
                        (REV_ASSOCD (Var y ty') ilist (Var y ty'))) =
                   (?y ty'.
                        ~(~(Var x ty = Var y ty')
                          ==> ~VFREE_IN (Var y ty') t) /\
                        VFREE_IN (Var u uty)
                        (REV_ASSOCD (Var y ty') ilist (Var y ty')))) [51]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_ CONJ_TAC [ALL_TAC; MESON_TAC []]),10,13,15,38,50;
              ~(~(Var x ty = Var u uty)
                ==> ~(?y ty'.
                          VFREE_IN (Var y ty') t /\
                          ~(Var y ty' = Var x ty) /\
                          VFREE_IN (Var u uty)
                          (REV_ASSOCD (Var y ty') ilist (Var y ty')))) =
              (?y ty'.
                   ~(~(Var x ty = Var y ty')
                     ==> ~VFREE_IN (Var y ty') t) /\
                   VFREE_IN (Var u uty)
                   (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [52]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term "(a ==> ~c) /\\ (~a ==> (b <=> c)) ==> (~(~a ==> ~b) <=> c)"))),10,13,15,38,51;
              ~(~(Var x ty = Var u uty)
                ==> ~(?y ty'.
                          VFREE_IN (Var y ty') t /\
                          (if Var y ty' = Var x ty
                           then Var y ty' = Var u uty
                           else VFREE_IN (Var u uty)
                                (REV_ASSOCD (Var y ty') ilist
                                (Var y ty'))))) =
              (?y ty'.
                   ~(~(Var x ty = Var y ty')
                     ==> ~VFREE_IN (Var y ty') t) /\
                   VFREE_IN (Var u uty)
                   (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [53]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [TAUT (parse_term "(if b then F else c) <=> ~b /\\ c")]),10,13,15,38,52;
              (~(Var x ty = Var u uty) /\
               (?y ty'.
                    VFREE_IN (Var y ty') t /\
                    (if Var y ty' = Var x ty
                     then Var y ty' = Var u uty
                     else VFREE_IN (Var u uty)
                          (REV_ASSOCD (Var y ty') ilist (Var y ty'))))) =
              (?y ty'.
                   (~(Var x ty = Var y ty') /\ VFREE_IN (Var y ty') t) /\
                   VFREE_IN (Var u uty)
                   (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "~a /\\ b <=> ~(~a ==> ~b)")]),10,13,15,38,53;
              (~(Var x ty = Var u uty) /\
               (?y ty'.
                    VFREE_IN (Var y ty') t /\
                    (if ~(Var y ty' = Var x ty)
                     then VFREE_IN (Var u uty)
                          (REV_ASSOCD (Var y ty') ilist (Var y ty'))
                     else Var y ty' = Var u uty))) =
              (?y ty'.
                   (~(Var x ty = Var y ty') /\ VFREE_IN (Var y ty') t) /\
                   VFREE_IN (Var u uty)
                   (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [TAUT (parse_term "(if ~b then x:bool else y) <=> (if b then y else x)")]),10,13,15,38,54;
              (~(Var x ty = Var u uty) /\
               (?y ty'.
                    VFREE_IN (Var y ty') t /\
                    (if ~(Var y ty' = Var x ty)
                     then VFREE_IN (Var u uty)
                          (REV_ASSOCD (Var y ty') ilist (Var y ty'))
                     else VFREE_IN (Var u uty) (Var y ty')))) =
              (?y ty'.
                   (~(Var x ty = Var y ty') /\ VFREE_IN (Var y ty') t) /\
                   VFREE_IN (Var u uty)
                   (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [56]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [VFREE_IN]),10,13,15,38,55;
              (~(Var x ty = Var u uty) /\
               (?y ty'.
                    VFREE_IN (Var y ty') t /\
                    VFREE_IN (Var u uty)
                    (if ~(Var y ty' = Var x ty)
                     then REV_ASSOCD (Var y ty') ilist (Var y ty')
                     else Var y ty'))) =
              (?y ty'.
                   (~(Var x ty = Var y ty') /\ VFREE_IN (Var y ty') t) /\
                   VFREE_IN (Var u uty)
                   (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [57]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),10,13,15,38,56;
              (~(Var x ty = Var u uty) /\
               (?y ty'.
                    VFREE_IN (Var y ty') t /\
                    VFREE_IN (Var u uty)
                    (REV_ASSOCD (Var y ty')
                     (FILTER (\(s',s). ~(s = Var x ty)) ilist)
                    (Var y ty')))) =
              (?y ty'.
                   (~(Var x ty = Var y ty') /\ VFREE_IN (Var y ty') t) /\
                   VFREE_IN (Var u uty)
                   (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [58]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [REV_ASSOCD; REV_ASSOCD_FILTER]),10,13,15,38,57;
              (~(Var x ty = Var u uty) /\
               (?y ty.
                    VFREE_IN (Var y ty) t /\
                    VFREE_IN (Var u uty)
                    (REV_ASSOCD (Var y ty) ilist' (Var y ty)))) =
              (?y ty'.
                   (~(Var x ty = Var y ty') /\ VFREE_IN (Var y ty') t) /\
                   VFREE_IN (Var u uty)
                   (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [59]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXPAND_TAC "ilist'"),10,13,15,38,58;
              (~(Var x ty = Var u uty) /\
               VFREE_IN (Var u uty) (VSUBST ilist' t)) =
              (?y ty'.
                   (~(Var x ty = Var y ty') /\ VFREE_IN (Var y ty') t) /\
                   VFREE_IN (Var u uty)
                   (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [60]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,13,15,38,59;
              (~(Var x ty = Var u uty) /\ VFREE_IN (Var u uty) t') =
              (?y ty'.
                   (~(Var x ty = Var y ty') /\ VFREE_IN (Var y ty') t) /\
                   VFREE_IN (Var u uty)
                   (REV_ASSOCD (Var y ty') ilist (Var y ty'))) [61]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXPAND_TAC "t'"),10,13,15,38,60;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VFREE_IN]),10,13,15,38,61;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),10,13,15,16,37;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (LET_TAC),10,13,14;
      qed by MIZ3_HOL_BRANCHES [""] 1 (LET_TAC),10,12;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),10,11;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),9;
  !a0 a1 a2.
      (!u uty ilist.
           VFREE_IN (Var u uty) (VSUBST ilist a2) =
           (?y ty.
                VFREE_IN (Var y ty) a2 /\
                VFREE_IN (Var u uty)
                (REV_ASSOCD (Var y ty) ilist (Var y ty))))
      ==> (!u uty ilist.
               VFREE_IN (Var u uty)
               (let ilist' = FILTER (\(s',s). ~(s = Var a0 a1)) ilist in
                let t' = VSUBST ilist' a2 in
                if EX
                   (\(s',s). VFREE_IN (Var a0 a1) s' /\ VFREE_IN s a2)
                   ilist'
                then let z = VARIANT t' a0 a1 in
                     let ilist'' = CONS (Var z a1,Var a0 a1) ilist' in
                     Abs z a1 (VSUBST ilist'' a2)
                else Abs a0 a1 t') =
               (?y ty.
                    (~(Var a0 a1 = Var y ty) /\ VFREE_IN (Var y ty) a2) /\
                    VFREE_IN (Var u uty)
                    (REV_ASSOCD (Var y ty) ilist (Var y ty)))) [62] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x:string"; parse_term "ty:type"; parse_term "t:term"]),8;
  (!a0 a1 u uty ilist.
       VFREE_IN (Var u uty) (REV_ASSOCD (Var a0 a1) ilist (Var a0 a1)) =
       (?y ty.
            Var a0 a1 = Var y ty /\
            VFREE_IN (Var u uty)
            (REV_ASSOCD (Var y ty) ilist (Var y ty)))) /\
  (!a0 a1.
       (!u uty ilist.
            VFREE_IN (Var u uty) (VSUBST ilist a0) =
            (?y ty.
                 VFREE_IN (Var y ty) a0 /\
                 VFREE_IN (Var u uty)
                 (REV_ASSOCD (Var y ty) ilist (Var y ty)))) /\
       (!u uty ilist.
            VFREE_IN (Var u uty) (VSUBST ilist a1) =
            (?y ty.
                 VFREE_IN (Var y ty) a1 /\
                 VFREE_IN (Var u uty)
                 (REV_ASSOCD (Var y ty) ilist (Var y ty))))
       ==> (!u uty ilist.
                (VFREE_IN (Var u uty) (VSUBST ilist a0) \/
                 VFREE_IN (Var u uty) (VSUBST ilist a1)) =
                (?y ty.
                     (VFREE_IN (Var y ty) a0 \/ VFREE_IN (Var y ty) a1) /\
                     VFREE_IN (Var u uty)
                     (REV_ASSOCD (Var y ty) ilist (Var y ty))))) /\
  (!a0 a1 a2.
       (!u uty ilist.
            VFREE_IN (Var u uty) (VSUBST ilist a2) =
            (?y ty.
                 VFREE_IN (Var y ty) a2 /\
                 VFREE_IN (Var u uty)
                 (REV_ASSOCD (Var y ty) ilist (Var y ty))))
       ==> (!u uty ilist.
                VFREE_IN (Var u uty)
                (let ilist' = FILTER (\(s',s). ~(s = Var a0 a1)) ilist in
                 let t' = VSUBST ilist' a2 in
                 if EX
                    (\(s',s). VFREE_IN (Var a0 a1) s' /\ VFREE_IN s a2)
                    ilist'
                 then let z = VARIANT t' a0 a1 in
                      let ilist'' = CONS (Var z a1,Var a0 a1) ilist' in
                      Abs z a1 (VSUBST ilist'' a2)
                 else Abs a0 a1 t') =
                (?y ty.
                     (~(Var a0 a1 = Var y ty) /\
                      VFREE_IN (Var y ty) a2) /\
                     VFREE_IN (Var u uty)
                     (REV_ASSOCD (Var y ty) ilist (Var y ty))))) [63]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),2,7,62;
  (!a0 a1 u uty ilist.
       VFREE_IN (Var u uty) (VSUBST ilist (Var a0 a1)) =
       (?y ty.
            VFREE_IN (Var y ty) (Var a0 a1) /\
            VFREE_IN (Var u uty)
            (REV_ASSOCD (Var y ty) ilist (Var y ty)))) /\
  (!a u uty ilist.
       VFREE_IN (Var u uty) (VSUBST ilist (Equal a)) =
       (?y ty.
            VFREE_IN (Var y ty) (Equal a) /\
            VFREE_IN (Var u uty)
            (REV_ASSOCD (Var y ty) ilist (Var y ty)))) /\
  (!a u uty ilist.
       VFREE_IN (Var u uty) (VSUBST ilist (Select a)) =
       (?y ty.
            VFREE_IN (Var y ty) (Select a) /\
            VFREE_IN (Var u uty)
            (REV_ASSOCD (Var y ty) ilist (Var y ty)))) /\
  (!a0 a1.
       (!u uty ilist.
            VFREE_IN (Var u uty) (VSUBST ilist a0) =
            (?y ty.
                 VFREE_IN (Var y ty) a0 /\
                 VFREE_IN (Var u uty)
                 (REV_ASSOCD (Var y ty) ilist (Var y ty)))) /\
       (!u uty ilist.
            VFREE_IN (Var u uty) (VSUBST ilist a1) =
            (?y ty.
                 VFREE_IN (Var y ty) a1 /\
                 VFREE_IN (Var u uty)
                 (REV_ASSOCD (Var y ty) ilist (Var y ty))))
       ==> (!u uty ilist.
                VFREE_IN (Var u uty) (VSUBST ilist (Comb a0 a1)) =
                (?y ty.
                     VFREE_IN (Var y ty) (Comb a0 a1) /\
                     VFREE_IN (Var u uty)
                     (REV_ASSOCD (Var y ty) ilist (Var y ty))))) /\
  (!a0 a1 a2.
       (!u uty ilist.
            VFREE_IN (Var u uty) (VSUBST ilist a2) =
            (?y ty.
                 VFREE_IN (Var y ty) a2 /\
                 VFREE_IN (Var u uty)
                 (REV_ASSOCD (Var y ty) ilist (Var y ty))))
       ==> (!u uty ilist.
                VFREE_IN (Var u uty) (VSUBST ilist (Abs a0 a1 a2)) =
                (?y ty.
                     VFREE_IN (Var y ty) (Abs a0 a1 a2) /\
                     VFREE_IN (Var u uty)
                     (REV_ASSOCD (Var y ty) ilist (Var y ty))))) [64]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [VFREE_IN; VSUBST; term_DISTINCT]),63;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),64;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Sum type to model exception-raising.                                      *)
(* ------------------------------------------------------------------------- *)

let result_INDUCT,result_RECURSION = define_type
 "result = Clash term | Result term";;

let result_INJ = (Miz3_inline.theorem "@binding:Model/syntax.ml:495:4:result_INJ:0" {miz|(!a a'. (Clash a = Clash a') = a = a') /\
(!a a'. (Result a = Result a') = a = a') [1] by ACCEPT_TAC (injectivity "result");
|miz});;

let result_DISTINCT = (Miz3_inline.theorem "@binding:Model/syntax.ml:497:4:result_DISTINCT:0" {miz|!a a'. ~(Clash a = Result a') [1] by ACCEPT_TAC (distinctness "result");
|miz});;

(* ------------------------------------------------------------------------- *)
(* Discriminators and extractors. (Nicer to pattern-match...)                *)
(* ------------------------------------------------------------------------- *)

let IS_RESULT = define
 `(IS_RESULT(Clash t) = F) /\
  (IS_RESULT(Result t) = T)`;;

let IS_CLASH = define
 `(IS_CLASH(Clash t) = T) /\
  (IS_CLASH(Result t) = F)`;;

let RESULT = define
 `RESULT(Result t) = t`;;

let CLASH = define
 `CLASH(Clash t) = t`;;

(* ------------------------------------------------------------------------- *)
(* We want induction/recursion on term size next.                            *)
(* ------------------------------------------------------------------------- *)

let rec sizeof = define
 `(sizeof (Var x ty) = 1) /\
  (sizeof (Equal ty) = 1) /\
  (sizeof (Select ty) = 1) /\
  (sizeof (Comb s t) = 1 + sizeof s + sizeof t) /\
  (sizeof (Abs x ty t) = 2 + sizeof t)`;;

let SIZEOF_VSUBST = Miz3_inline.prove
 (`!t ilist. (!s' s. MEM (s',s) ilist ==> ?x ty. s' = Var x ty)
             ==> (sizeof (VSUBST ilist t) = sizeof t)`,
  ("@binding:Model/syntax.ml:528:4:SIZEOF_VSUBST:0", {miz|!t ilist.
    (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
    ==> sizeof (VSUBST ilist t) = sizeof t [1]
proof
  !x ty ilist.
      (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
      ==> sizeof (REV_ASSOCD (Var x ty) ilist (Var x ty)) = 1 [2]
  proof
    let x be (char)list;
    let ty be type;
    !s s' l.
    ((!s' s. MEM (s',s) l ==> (?x ty. s' = Var x ty))
    ==> sizeof (REV_ASSOCD (Var x ty) l (Var x ty)) = 1)
    ==> (!s'' s'''.
       s'',s''' = s',s \/ MEM (s'',s''') l ==> (?x ty. s'' = Var x ty))
    ==> sizeof
    (if s = Var x ty then s' else REV_ASSOCD (Var x ty) l (Var x ty)) =
    1 [3]
    proof
      let s s' be term;
      let l be (term#term)list;
      (!s'' s'''.
           s'' = s' /\ s''' = s \/ MEM (s'',s''') l
           ==> (?x ty. s'' = Var x ty))
      ==> ((!s' s. MEM (s',s) l ==> (?x ty. s' = Var x ty))
           ==> sizeof (REV_ASSOCD (Var x ty) l (Var x ty)) = 1)
      ==> sizeof
          (if s = Var x ty
           then s'
           else REV_ASSOCD (Var x ty) l (Var x ty)) =
          1 [4]
      proof
        assume !s'' s'''.
                   s'' = s' /\ s''' = s \/ MEM (s'',s''') l
                   ==> (?x ty. s'' = Var x ty) [5];
        assume (!s' s. MEM (s',s) l ==> (?x ty. s' = Var x ty))
               ==> sizeof (REV_ASSOCD (Var x ty) l (Var x ty)) = 1 [6];
        s = Var x ty ==> sizeof s' = 1 [7]
        proof
          assume s = Var x ty [8];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [sizeof]),6,5,8;
        ~(s = Var x ty)
        ==> sizeof (REV_ASSOCD (Var x ty) l (Var x ty)) = 1 [9]
        proof
          assume ~(s = Var x ty) [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [sizeof]),6,5,10;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),6,5,7,9;
      ((!s' s. MEM (s',s) l ==> (?x ty. s' = Var x ty))
       ==> sizeof (REV_ASSOCD (Var x ty) l (Var x ty)) = 1)
      ==> (!s'' s'''.
               s'' = s' /\ s''' = s \/ MEM (s'',s''') l
               ==> (?x ty. s'' = Var x ty))
      ==> sizeof
          (if s = Var x ty
           then s'
           else REV_ASSOCD (Var x ty) l (Var x ty)) =
          1 [11] by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),4;
    qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PAIR_EQ]),11;
    !p1 p2 a1.
    ((!s' s. MEM (s',s) a1 ==> (?x ty. s' = Var x ty))
    ==> sizeof (REV_ASSOCD (Var x ty) a1 (Var x ty)) = 1)
    ==> (!s' s. s',s = p1,p2 \/ MEM (s',s) a1 ==> (?x ty. s' = Var x ty))
    ==> sizeof
    (if p2 = Var x ty then p1 else REV_ASSOCD (Var x ty) a1 (Var x ty)) =
    1 [12]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "s':term"; parse_term "s:term"; parse_term "l:(term#term)list"]),3;
    ((!s' s. MEM (s',s) ([] :(term#term)list) ==> (?x ty. s' = Var x ty))
    ==> sizeof (REV_ASSOCD (Var x ty) ([] :(term#term)list) (Var x ty)) = 1) /\
    (!a0 a1.
    ((!s' s. MEM (s',s) a1 ==> (?x ty. s' = Var x ty))
    ==> sizeof (REV_ASSOCD (Var x ty) a1 (Var x ty)) = 1)
    ==> (!s' s. MEM (s',s) (CONS a0 a1) ==> (?x ty. s' = Var x ty))
    ==> sizeof (REV_ASSOCD (Var x ty) (CONS a0 a1) (Var x ty)) = 1) [13]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEM; REV_ASSOCD; sizeof; FORALL_PAIR_THM]),12;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC list_INDUCT),13;
  !a0 a1 ilist.
      (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
      ==> sizeof (REV_ASSOCD (Var a0 a1) ilist (Var a0 a1)) = 1 [14]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:string"; parse_term "ty:type"]),2;
  !a0 a1.
      (!ilist.
           (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
           ==> sizeof (VSUBST ilist a0) = sizeof a0) /\
      (!ilist.
           (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
           ==> sizeof (VSUBST ilist a1) = sizeof a1)
      ==> (!ilist.
               (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
               ==> 1 +
                   sizeof (VSUBST ilist a0) +
                   sizeof (VSUBST ilist a1) =
                   1 + sizeof a0 + sizeof a1) [15] from MESON_TAC [];
  !x ty t.
      (!ilist.
           (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
           ==> sizeof (VSUBST ilist t) = sizeof t)
      ==> (!ilist.
               (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
               ==> sizeof
                   (let ilist' =
                        FILTER (\(s',s). ~(s = Var x ty)) ilist in
                    let t' = VSUBST ilist' t in
                    if EX
                       (\(s',s).
                            VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                       ilist'
                    then let z = VARIANT t' x ty in
                         let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                         Abs z ty (VSUBST ilist'' t)
                    else Abs x ty t') =
                   2 + sizeof t) [16]
  proof
    let x be (char)list;
    let ty be type;
    let t be term;
    (!ilist.
    (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
    ==> sizeof (VSUBST ilist t) = sizeof t)
    ==> (!ilist.
    (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
    ==> sizeof
       (let ilist' = FILTER (\(s',s). ~(s = Var x ty)) ilist in
        let t' = VSUBST ilist' t in
        if EX (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t) ilist'
        then let z = VARIANT t' x ty in
             let ilist'' = CONS (Var z ty,Var x ty) ilist' in
             Abs z ty (VSUBST ilist'' t)
        else Abs x ty t') =
       2 + sizeof t) [17]
    proof
      assume !ilist.
                 (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
                 ==> sizeof (VSUBST ilist t) = sizeof t [18];
      !ilist.
          (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
          ==> sizeof
              (let ilist' = FILTER (\(s',s). ~(s = Var x ty)) ilist in
               let t' = VSUBST ilist' t in
               if EX (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                  ilist'
               then let z = VARIANT t' x ty in
                    let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                    Abs z ty (VSUBST ilist'' t)
               else Abs x ty t') =
              2 + sizeof t [19]
      proof
        let ilist be (term#term)list;
        (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
        ==> sizeof
            (let ilist' = FILTER (\(s',s). ~(s = Var x ty)) ilist in
             let t' = VSUBST ilist' t in
             if EX (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                ilist'
             then let z = VARIANT t' x ty in
                  let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                  Abs z ty (VSUBST ilist'' t)
             else Abs x ty t') =
            2 + sizeof t [20]
        proof
          assume !s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty) [21];
          !ilist'.
              FILTER (\(s',s). ~(s = Var x ty)) ilist = ilist'
              ==> sizeof
                  (let t' = VSUBST ilist' t in
                   if EX
                      (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                      ilist'
                   then let z = VARIANT t' x ty in
                        let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                        Abs z ty (VSUBST ilist'' t)
                   else Abs x ty t') =
                  2 + sizeof t [22]
          proof
            let ilist' be (term#term)list;
            assume FILTER (\(s',s). ~(s = Var x ty)) ilist = ilist' [23];
            !t'.
                VSUBST ilist' t = t'
                ==> sizeof
                    (if EX
                        (\(s',s).
                             VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                        ilist'
                     then let z = VARIANT t' x ty in
                          let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                          Abs z ty (VSUBST ilist'' t)
                     else Abs x ty t') =
                    2 + sizeof t [24]
            proof
              let t' be term;
              assume VSUBST ilist' t = t' [25];
              EX (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
              ilist'
              ==> sizeof
                  (let z = VARIANT t' x ty in
                   let ilist'' = CONS (Var z ty,Var x ty) ilist' in
                   Abs z ty (VSUBST ilist'' t)) =
                  2 + sizeof t [26]
              proof
                assume EX
                       (\(s',s).
                            VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                       ilist' [27];
                !z ilist''.
                    CONS (Var z ty,Var x ty) ilist' = ilist''
                    ==> VARIANT t' x ty = z
                    ==> sizeof (Abs z ty (VSUBST ilist'' t)) =
                        2 + sizeof t [28]
                proof
                  let z be (char)list;
                  let ilist'' be (term#term)list;
                  assume CONS (Var z ty,Var x ty) ilist' = ilist'' [29];
                  assume VARIANT t' x ty = z [30];
                  !s' s.
                      s' = Var z ty /\ s = Var x ty \/
                      MEM (s',s) ilist'
                      ==> (?x ty. s' = Var x ty) [31]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEM_FILTER]),21,23,25,27,30,29;
                  !s' s.
                      MEM (s',s) (CONS (Var z ty,Var x ty) ilist')
                      ==> (?x ty. s' = Var x ty) [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MEM; PAIR_EQ]),21,23,25,27,30,29,31;
                  !s' s. MEM (s',s) ilist'' ==> (?x ty. s' = Var x ty) [33]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "ilist''"),21,23,25,27,30,29,32;
                  sizeof (VSUBST ilist'' t) = sizeof t [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),18,21,23,25,27,30,29,33;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [sizeof; EQ_ADD_LCANCEL]),18,21,23,25,27,30,29,34;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),18,21,23,25,27,28;
              ~EX (\(s',s). VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
               ilist'
              ==> sizeof (Abs x ty t') = 2 + sizeof t [35]
              proof
                assume ~EX
                        (\(s',s).
                             VFREE_IN (Var x ty) s' /\ VFREE_IN s t)
                        ilist' [36];
                sizeof t' = sizeof t [37]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [MEM_FILTER]),18,21,23,25,36;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [sizeof; EQ_ADD_LCANCEL]),18,21,23,25,36,37;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),18,21,23,25,26,35;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (LET_TAC),18,21,23,24;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (LET_TAC),18,21,22;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),18,20;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "ilist:(term#term)list")),18,19;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),17;
  !a0 a1 a2.
      (!ilist.
           (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
           ==> sizeof (VSUBST ilist a2) = sizeof a2)
      ==> (!ilist.
               (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
               ==> sizeof
                   (let ilist' =
                        FILTER (\(s',s). ~(s = Var a0 a1)) ilist in
                    let t' = VSUBST ilist' a2 in
                    if EX
                       (\(s',s).
                            VFREE_IN (Var a0 a1) s' /\ VFREE_IN s a2)
                       ilist'
                    then let z = VARIANT t' a0 a1 in
                         let ilist'' = CONS (Var z a1,Var a0 a1) ilist' in
                         Abs z a1 (VSUBST ilist'' a2)
                    else Abs a0 a1 t') =
                   2 + sizeof a2) [38] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x:string"; parse_term "ty:type"; parse_term "t:term"]),16;
  (!a0 a1.
       (!ilist.
            (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
            ==> sizeof (VSUBST ilist a0) = sizeof a0) /\
       (!ilist.
            (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
            ==> sizeof (VSUBST ilist a1) = sizeof a1)
       ==> (!ilist.
                (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
                ==> 1 +
                    sizeof (VSUBST ilist a0) +
                    sizeof (VSUBST ilist a1) =
                    1 + sizeof a0 + sizeof a1)) /\
  (!a0 a1 a2.
       (!ilist.
            (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
            ==> sizeof (VSUBST ilist a2) = sizeof a2)
       ==> (!ilist.
                (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
                ==> sizeof
                    (let ilist' =
                         FILTER (\(s',s). ~(s = Var a0 a1)) ilist in
                     let t' = VSUBST ilist' a2 in
                     if EX
                        (\(s',s).
                             VFREE_IN (Var a0 a1) s' /\ VFREE_IN s a2)
                        ilist'
                     then let z = VARIANT t' a0 a1 in
                          let ilist'' =
                              CONS (Var z a1,Var a0 a1) ilist' in
                          Abs z a1 (VSUBST ilist'' a2)
                     else Abs a0 a1 t') =
                    2 + sizeof a2)) [39]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),15,38;
  (!a0 a1 ilist.
       (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
       ==> sizeof (REV_ASSOCD (Var a0 a1) ilist (Var a0 a1)) = 1) /\
  (!a0 a1.
       (!ilist.
            (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
            ==> sizeof (VSUBST ilist a0) = sizeof a0) /\
       (!ilist.
            (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
            ==> sizeof (VSUBST ilist a1) = sizeof a1)
       ==> (!ilist.
                (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
                ==> 1 +
                    sizeof (VSUBST ilist a0) +
                    sizeof (VSUBST ilist a1) =
                    1 + sizeof a0 + sizeof a1)) /\
  (!a0 a1 a2.
       (!ilist.
            (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
            ==> sizeof (VSUBST ilist a2) = sizeof a2)
       ==> (!ilist.
                (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
                ==> sizeof
                    (let ilist' =
                         FILTER (\(s',s). ~(s = Var a0 a1)) ilist in
                     let t' = VSUBST ilist' a2 in
                     if EX
                        (\(s',s).
                             VFREE_IN (Var a0 a1) s' /\ VFREE_IN s a2)
                        ilist'
                     then let z = VARIANT t' a0 a1 in
                          let ilist'' =
                              CONS (Var z a1,Var a0 a1) ilist' in
                          Abs z a1 (VSUBST ilist'' a2)
                     else Abs a0 a1 t') =
                    2 + sizeof a2)) [40]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),14,39;
  (!a0 a1 ilist.
       (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
       ==> sizeof (VSUBST ilist (Var a0 a1)) = sizeof (Var a0 a1)) /\
  (!a ilist.
       (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
       ==> sizeof (VSUBST ilist (Equal a)) = sizeof (Equal a)) /\
  (!a ilist.
       (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
       ==> sizeof (VSUBST ilist (Select a)) = sizeof (Select a)) /\
  (!a0 a1.
       (!ilist.
            (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
            ==> sizeof (VSUBST ilist a0) = sizeof a0) /\
       (!ilist.
            (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
            ==> sizeof (VSUBST ilist a1) = sizeof a1)
       ==> (!ilist.
                (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
                ==> sizeof (VSUBST ilist (Comb a0 a1)) =
                    sizeof (Comb a0 a1))) /\
  (!a0 a1 a2.
       (!ilist.
            (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
            ==> sizeof (VSUBST ilist a2) = sizeof a2)
       ==> (!ilist.
                (!s' s. MEM (s',s) ilist ==> (?x ty. s' = Var x ty))
                ==> sizeof (VSUBST ilist (Abs a0 a1 a2)) =
                    sizeof (Abs a0 a1 a2))) [41]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [VSUBST; sizeof]),40;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),41;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Prove existence of INST_CORE.                                             *)
(* ------------------------------------------------------------------------- *)

let INST_CORE_EXISTS = Miz3_inline.prove
 (`?INST_CORE.
  (!env tyin x ty.
        INST_CORE env tyin (Var x ty) =
          let tm = Var x ty
          and tm' = Var x (TYPE_SUBST tyin ty) in
         if REV_ASSOCD tm' env tm = tm then Result tm' else Clash tm') /\
  (!env tyin ty.
        INST_CORE env tyin (Equal ty) = Result(Equal(TYPE_SUBST tyin ty))) /\
  (!env tyin ty.
        INST_CORE env tyin (Select ty) = Result(Select(TYPE_SUBST tyin ty))) /\
  (!env tyin s t.
        INST_CORE env tyin (Comb s t) =
            let sres = INST_CORE env tyin s in
            if IS_CLASH sres then sres else
            let tres = INST_CORE env tyin t in
            if IS_CLASH tres then tres else
            let s' = RESULT sres and t' = RESULT tres in
            Result (Comb s' t')) /\
  (!env tyin x ty t.
        INST_CORE env tyin (Abs x ty t) =
            let ty' = TYPE_SUBST tyin ty in
            let env' = CONS (Var x ty,Var x ty') env in
            let tres = INST_CORE env' tyin t in
            if IS_RESULT tres then Result(Abs x ty' (RESULT tres)) else
            let w = CLASH tres in
            if ~(w = Var x ty') then tres else
            let x' = VARIANT (RESULT(INST_CORE [] tyin t)) x ty' in
            INST_CORE env tyin (Abs x' ty (VSUBST [Var x' ty,Var x ty] t)))`,
  ("@binding:Model/syntax.ml:554:4:INST_CORE_EXISTS:0", {miz|?INST_CORE.
    (!env tyin x ty.
         INST_CORE env tyin (Var x ty) =
         (let tm = Var x ty
          and tm' = Var x (TYPE_SUBST tyin ty) in
          if REV_ASSOCD tm' env tm = tm then Result tm' else Clash tm')) /\
    (!env tyin ty.
         INST_CORE env tyin (Equal ty) =
         Result (Equal (TYPE_SUBST tyin ty))) /\
    (!env tyin ty.
         INST_CORE env tyin (Select ty) =
         Result (Select (TYPE_SUBST tyin ty))) /\
    (!env tyin s t.
         INST_CORE env tyin (Comb s t) =
         (let sres = INST_CORE env tyin s in
          if IS_CLASH sres
          then sres
          else let tres = INST_CORE env tyin t in
               if IS_CLASH tres
               then tres
               else let s' = RESULT sres
                    and t' = RESULT tres in
                    Result (Comb s' t'))) /\
    (!env tyin x ty t.
         INST_CORE env tyin (Abs x ty t) =
         (let ty' = TYPE_SUBST tyin ty in
          let env' = CONS (Var x ty,Var x ty') env in
          let tres = INST_CORE env' tyin t in
          if IS_RESULT tres
          then Result (Abs x ty' (RESULT tres))
          else let w = CLASH tres in
               if ~(w = Var x ty')
               then tres
               else let x' =
                        VARIANT (RESULT (INST_CORE [] tyin t)) x ty' in
                    INST_CORE env tyin
                    (Abs x' ty (VSUBST [Var x' ty,Var x ty] t)))) [1]
proof
  !INST_CORE' x ty env tyin t.
      IS_RESULT
      (INST_CORE'
      (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t))
      ==> sizeof t < 2 + sizeof t [2]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let x be (char)list;
    let ty be type;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let t be term;
    assume IS_RESULT
           (INST_CORE'
           (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t)) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),3;
  !INST_CORE' x ty env tyin t.
      ~IS_RESULT
       (INST_CORE'
       (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t))
      ==> sizeof t < 2 + sizeof t [4]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let x be (char)list;
    let ty be type;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let t be term;
    assume ~IS_RESULT
            (INST_CORE'
            (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t)) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),5;
  !INST_CORE' x ty env tyin t.
      CLASH
      (INST_CORE'
      (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t)) =
      Var x (TYPE_SUBST tyin ty)
      ==> ~IS_RESULT
           (INST_CORE'
           (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t))
      ==> sizeof t < 2 + sizeof t [6]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let x be (char)list;
    let ty be type;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let t be term;
    assume CLASH
           (INST_CORE'
           (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t)) =
           Var x (TYPE_SUBST tyin ty) [7];
    assume ~IS_RESULT
            (INST_CORE'
            (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t)) [8];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),8,7;
  !INST_CORE' x ty env tyin t.
      ~(CLASH
        (INST_CORE'
        (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t)) =
        Var x (TYPE_SUBST tyin ty))
      ==> ~IS_RESULT
           (INST_CORE'
           (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t))
      ==> sizeof t <= 2 + sizeof t [9]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let x be (char)list;
    let ty be type;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let t be term;
    assume ~(CLASH
             (INST_CORE'
             (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t)) =
             Var x (TYPE_SUBST tyin ty)) [10];
    assume ~IS_RESULT
            (INST_CORE'
            (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t)) [11];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),11,10;
  !INST_CORE' (env :(term#term)list) (tyin :(type#type)list) s t.
      IS_CLASH
      (INST_CORE' ((env :(term#term)list),(tyin :(type#type)list),s))
      ==> sizeof s <= 1 + sizeof s + sizeof t [12]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let s t be term;
    assume IS_CLASH (INST_CORE' (env,tyin,s)) [13];
  qed by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),13;
  !INST_CORE' (env :(term#term)list) (tyin :(type#type)list) s t.
      ~IS_CLASH
       (INST_CORE' ((env :(term#term)list),(tyin :(type#type)list),s))
      ==> sizeof t < 1 + sizeof s + sizeof t [14]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let s t be term;
    assume ~IS_CLASH (INST_CORE' (env,tyin,s)) [15];
  qed by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),15;
  !INST_CORE' (env :(term#term)list) (tyin :(type#type)list) s t.
      IS_CLASH
      (INST_CORE' ((env :(term#term)list),(tyin :(type#type)list),t))
      ==> ~IS_CLASH
           (INST_CORE'
           ((env :(term#term)list),(tyin :(type#type)list),s))
      ==> sizeof t <= 1 + sizeof s + sizeof t [16]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let s t be term;
    assume IS_CLASH (INST_CORE' (env,tyin,t)) [17];
    assume ~IS_CLASH (INST_CORE' (env,tyin,s)) [18];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),18,17;
  !INST_CORE' (env :(term#term)list) (tyin :(type#type)list) s t.
      ~IS_CLASH
       (INST_CORE' ((env :(term#term)list),(tyin :(type#type)list),t))
      ==> ~IS_CLASH
           (INST_CORE'
           ((env :(term#term)list),(tyin :(type#type)list),s))
      ==> sizeof t < 1 + sizeof s + sizeof t [19]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let s t be term;
    assume ~IS_CLASH (INST_CORE' (env,tyin,t)) [20];
    assume ~IS_CLASH (INST_CORE' (env,tyin,s)) [21];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),21,20;
  !INST_CORE' (env :(term#term)list) (tyin :(type#type)list) s t.
      ~IS_CLASH
       (INST_CORE' ((env :(term#term)list),(tyin :(type#type)list),t))
      ==> ~IS_CLASH
           (INST_CORE'
           ((env :(term#term)list),(tyin :(type#type)list),s))
      ==> sizeof s < 1 + sizeof s + sizeof t [22]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let s t be term;
    assume ~IS_CLASH (INST_CORE' (env,tyin,t)) [23];
    assume ~IS_CLASH (INST_CORE' (env,tyin,s)) [24];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),24,23;
  !t. sizeof t < 2 + sizeof t [25]
  proof
    let t be term;
  qed from ARITH_TAC;
  !s t. sizeof s < 1 + sizeof s + sizeof t [26]
  proof
    let s t be term;
  qed from ARITH_TAC;
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
       (tyin:(type#type)list) (x:(char)list) (ty:type) (t:term).
       (IS_RESULT:result->bool)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((CONS:term#term->(term#term)list->(term#term)list)
        ((Var:(char)list->type->term) (x:(char)list) (ty:type),
         (Var:(char)list->type->term) (x:(char)list)
         ((TYPE_SUBST:(type#type)list->type->type)
          (tyin:(type#type)list)
         (ty:type)))
        (env:(term#term)list),
        (tyin:(type#type)list),
        (t:term)))
       ==> (sizeof:term->num) (t:term) <
           2 + (sizeof:term->num) (t:term)) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
       (tyin:(type#type)list) (x:(char)list) (ty:type) (t:term).
       ~(IS_RESULT:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x:(char)list) (ty:type),
          (Var:(char)list->type->term) (x:(char)list)
          ((TYPE_SUBST:(type#type)list->type->type)
           (tyin:(type#type)list)
          (ty:type)))
         (env:(term#term)list),
         (tyin:(type#type)list),
         (t:term)))
       ==> (sizeof:term->num) (t:term) <
           2 + (sizeof:term->num) (t:term)) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
       (tyin:(type#type)list) (x:(char)list) (ty:type) (t:term).
       ~(IS_RESULT:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x:(char)list) (ty:type),
          (Var:(char)list->type->term) (x:(char)list)
          ((TYPE_SUBST:(type#type)list->type->type)
           (tyin:(type#type)list)
          (ty:type)))
         (env:(term#term)list),
         (tyin:(type#type)list),
         (t:term))) /\
       (CLASH:result->term)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((CONS:term#term->(term#term)list->(term#term)list)
        ((Var:(char)list->type->term) (x:(char)list) (ty:type),
         (Var:(char)list->type->term) (x:(char)list)
         ((TYPE_SUBST:(type#type)list->type->type)
          (tyin:(type#type)list)
         (ty:type)))
        (env:(term#term)list),
        (tyin:(type#type)list),
        (t:term))) =
       (Var:(char)list->type->term) (x:(char)list)
       ((TYPE_SUBST:(type#type)list->type->type) (tyin:(type#type)list)
       (ty:type))
       ==> (sizeof:term->num) (t:term) <
           2 + (sizeof:term->num) (t:term)) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
       (tyin:(type#type)list) (x:(char)list) (ty:type) (t:term).
       ~(IS_RESULT:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x:(char)list) (ty:type),
          (Var:(char)list->type->term) (x:(char)list)
          ((TYPE_SUBST:(type#type)list->type->type)
           (tyin:(type#type)list)
          (ty:type)))
         (env:(term#term)list),
         (tyin:(type#type)list),
         (t:term))) /\
       ~((CLASH:result->term)
         ((INST_CORE':(term#term)list#(type#type)list#term->result)
         ((CONS:term#term->(term#term)list->(term#term)list)
          ((Var:(char)list->type->term) (x:(char)list) (ty:type),
           (Var:(char)list->type->term) (x:(char)list)
           ((TYPE_SUBST:(type#type)list->type->type)
            (tyin:(type#type)list)
           (ty:type)))
          (env:(term#term)list),
          (tyin:(type#type)list),
          (t:term))) =
         (Var:(char)list->type->term) (x:(char)list)
         ((TYPE_SUBST:(type#type)list->type->type)
          (tyin:(type#type)list)
         (ty:type)))
       ==> (sizeof:term->num) (t:term) <=
           2 + (sizeof:term->num) (t:term)) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (s:term) 
       (env:(term#term)list) (tyin:(type#type)list) (t:term).
       (IS_CLASH:result->bool)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((env:(term#term)list),(tyin:(type#type)list),(s:term)))
       ==> (sizeof:term->num) (s:term) <=
           1 +
           (sizeof:term->num) (s:term) +
           (sizeof:term->num) (t:term)) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (s:term) 
       (env:(term#term)list) (tyin:(type#type)list) (t:term).
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(s:term)))
       ==> (sizeof:term->num) (t:term) <
           1 +
           (sizeof:term->num) (s:term) +
           (sizeof:term->num) (t:term)) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (s:term) 
       (env:(term#term)list) (tyin:(type#type)list) (t:term).
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(s:term))) /\
       (IS_CLASH:result->bool)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((env:(term#term)list),(tyin:(type#type)list),(t:term)))
       ==> (sizeof:term->num) (t:term) <=
           1 +
           (sizeof:term->num) (s:term) +
           (sizeof:term->num) (t:term)) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (s:term) 
       (env:(term#term)list) (tyin:(type#type)list) (t:term).
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(s:term))) /\
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(t:term)))
       ==> (sizeof:term->num) (t:term) <
           1 +
           (sizeof:term->num) (s:term) +
           (sizeof:term->num) (t:term)) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (s:term) 
       (env:(term#term)list) (tyin:(type#type)list) (t:term).
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(s:term))) /\
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(t:term)))
       ==> (sizeof:term->num) (s:term) <
           1 +
           (sizeof:term->num) (s:term) +
           (sizeof:term->num) (t:term)) /\
  (!(t:term).
       (sizeof:term->num) (t:term) < 2 + (sizeof:term->num) (t:term)) /\
  (!(s:term) (t:term).
       (sizeof:term->num) (s:term) <
       1 + (sizeof:term->num) (s:term) + (sizeof:term->num) (t:term)) [27]
    by MIZ3_HOL_BRANCHES [] 11 (REPEAT STRIP_TAC),2,4,6,9,12,14,16,19,22,25,26;
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
       (tyin:(type#type)list) (x:(char)list) (ty:type) (t:term).
       (IS_RESULT:result->bool)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((CONS:term#term->(term#term)list->(term#term)list)
        ((Var:(char)list->type->term) (x:(char)list) (ty:type),
         (Var:(char)list->type->term) (x:(char)list)
         ((TYPE_SUBST:(type#type)list->type->type)
          (tyin:(type#type)list)
         (ty:type)))
        (env:(term#term)list),
        (tyin:(type#type)list),
        (t:term)))
       ==> (sizeof:term->num) (t:term) <
           (sizeof:term->num)
           ((Abs:(char)list->type->term->term) (x:(char)list) (ty:type)
           (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
       (tyin:(type#type)list) (x:(char)list) (ty:type) (t:term).
       ~(IS_RESULT:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x:(char)list) (ty:type),
          (Var:(char)list->type->term) (x:(char)list)
          ((TYPE_SUBST:(type#type)list->type->type)
           (tyin:(type#type)list)
          (ty:type)))
         (env:(term#term)list),
         (tyin:(type#type)list),
         (t:term)))
       ==> (sizeof:term->num) (t:term) <
           (sizeof:term->num)
           ((Abs:(char)list->type->term->term) (x:(char)list) (ty:type)
           (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
       (tyin:(type#type)list) (x:(char)list) (ty:type) (t:term).
       ~(IS_RESULT:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x:(char)list) (ty:type),
          (Var:(char)list->type->term) (x:(char)list)
          ((TYPE_SUBST:(type#type)list->type->type)
           (tyin:(type#type)list)
          (ty:type)))
         (env:(term#term)list),
         (tyin:(type#type)list),
         (t:term))) /\
       (CLASH:result->term)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((CONS:term#term->(term#term)list->(term#term)list)
        ((Var:(char)list->type->term) (x:(char)list) (ty:type),
         (Var:(char)list->type->term) (x:(char)list)
         ((TYPE_SUBST:(type#type)list->type->type)
          (tyin:(type#type)list)
         (ty:type)))
        (env:(term#term)list),
        (tyin:(type#type)list),
        (t:term))) =
       (Var:(char)list->type->term) (x:(char)list)
       ((TYPE_SUBST:(type#type)list->type->type) (tyin:(type#type)list)
       (ty:type))
       ==> (sizeof:term->num)
           ((Abs:(char)list->type->term->term)
            ((VARIANT:term->(char)list->type->(char)list)
             ((RESULT:result->term)
             ((INST_CORE':(term#term)list#(type#type)list#term->result)
             ([],(tyin:(type#type)list),(t:term))))
             (x:(char)list)
            ((TYPE_SUBST:(type#type)list->type->type)
             (tyin:(type#type)list)
            (ty:type)))
            (ty:type)
           ((VSUBST:(term#term)list->term->term)
            [(Var:(char)list->type->term)
             ((VARIANT:term->(char)list->type->(char)list)
              ((RESULT:result->term)
              ((INST_CORE':(term#term)list#(type#type)list#term->result)
              ([],(tyin:(type#type)list),(t:term))))
              (x:(char)list)
             ((TYPE_SUBST:(type#type)list->type->type)
              (tyin:(type#type)list)
             (ty:type)))
             (ty:type),
             (Var:(char)list->type->term) (x:(char)list) (ty:type)]
           (t:term))) <=
           (sizeof:term->num)
           ((Abs:(char)list->type->term->term) (x:(char)list) (ty:type)
           (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
       (tyin:(type#type)list) (x:(char)list) (ty:type) (t:term).
       ~(IS_RESULT:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x:(char)list) (ty:type),
          (Var:(char)list->type->term) (x:(char)list)
          ((TYPE_SUBST:(type#type)list->type->type)
           (tyin:(type#type)list)
          (ty:type)))
         (env:(term#term)list),
         (tyin:(type#type)list),
         (t:term))) /\
       (CLASH:result->term)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((CONS:term#term->(term#term)list->(term#term)list)
        ((Var:(char)list->type->term) (x:(char)list) (ty:type),
         (Var:(char)list->type->term) (x:(char)list)
         ((TYPE_SUBST:(type#type)list->type->type)
          (tyin:(type#type)list)
         (ty:type)))
        (env:(term#term)list),
        (tyin:(type#type)list),
        (t:term))) =
       (Var:(char)list->type->term) (x:(char)list)
       ((TYPE_SUBST:(type#type)list->type->type) (tyin:(type#type)list)
       (ty:type))
       ==> (sizeof:term->num) (t:term) <
           (sizeof:term->num)
           ((Abs:(char)list->type->term->term) (x:(char)list) (ty:type)
           (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
       (tyin:(type#type)list) (x:(char)list) (ty:type) (t:term).
       ~(IS_RESULT:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x:(char)list) (ty:type),
          (Var:(char)list->type->term) (x:(char)list)
          ((TYPE_SUBST:(type#type)list->type->type)
           (tyin:(type#type)list)
          (ty:type)))
         (env:(term#term)list),
         (tyin:(type#type)list),
         (t:term))) /\
       ~((CLASH:result->term)
         ((INST_CORE':(term#term)list#(type#type)list#term->result)
         ((CONS:term#term->(term#term)list->(term#term)list)
          ((Var:(char)list->type->term) (x:(char)list) (ty:type),
           (Var:(char)list->type->term) (x:(char)list)
           ((TYPE_SUBST:(type#type)list->type->type)
            (tyin:(type#type)list)
           (ty:type)))
          (env:(term#term)list),
          (tyin:(type#type)list),
          (t:term))) =
         (Var:(char)list->type->term) (x:(char)list)
         ((TYPE_SUBST:(type#type)list->type->type)
          (tyin:(type#type)list)
         (ty:type)))
       ==> (sizeof:term->num) (t:term) <=
           (sizeof:term->num)
           ((Abs:(char)list->type->term->term) (x:(char)list) (ty:type)
           (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (s:term) 
       (env:(term#term)list) (tyin:(type#type)list) (t:term).
       (IS_CLASH:result->bool)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((env:(term#term)list),(tyin:(type#type)list),(s:term)))
       ==> (sizeof:term->num) (s:term) <=
           (sizeof:term->num)
           ((Comb:term->term->term) (s:term) (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (s:term) 
       (env:(term#term)list) (tyin:(type#type)list) (t:term).
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(s:term)))
       ==> (sizeof:term->num) (t:term) <
           (sizeof:term->num)
           ((Comb:term->term->term) (s:term) (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (s:term) 
       (env:(term#term)list) (tyin:(type#type)list) (t:term).
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(s:term))) /\
       (IS_CLASH:result->bool)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((env:(term#term)list),(tyin:(type#type)list),(t:term)))
       ==> (sizeof:term->num) (t:term) <=
           (sizeof:term->num)
           ((Comb:term->term->term) (s:term) (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (s:term) 
       (env:(term#term)list) (tyin:(type#type)list) (t:term).
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(s:term))) /\
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(t:term)))
       ==> (sizeof:term->num) (t:term) <
           (sizeof:term->num)
           ((Comb:term->term->term) (s:term) (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (s:term) 
       (env:(term#term)list) (tyin:(type#type)list) (t:term).
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(s:term))) /\
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(t:term)))
       ==> (sizeof:term->num) (s:term) <
           (sizeof:term->num)
           ((Comb:term->term->term) (s:term) (t:term))) /\
  (!(x:(char)list) (ty:type) (t:term).
       (sizeof:term->num) (t:term) <
       (sizeof:term->num)
       ((Abs:(char)list->type->term->term) (x:(char)list) (ty:type)
       (t:term))) /\
  (!(s:term) (t:term).
       (sizeof:term->num) (s:term) <
       (sizeof:term->num) ((Comb:term->term->term) (s:term) (t:term))) [28] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [MEM;
  PAIR_EQ;
  term_INJ;
  RIGHT_EXISTS_AND_THM;
  LEFT_EXISTS_AND_THM;
  GSYM EXISTS_REFL;
  SIZEOF_VSUBST;
  LE_REFL;
  sizeof]),27;
  (WF:((term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)->bool)
  ((MEASURE:((term#term)list#(type#type)list#term->num)->(term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)
  (\((env:(term#term)list),(tyin:(type#type)list),(t:term)).
       (sizeof:term->num) (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
       (tyin:(type#type)list) (x:(char)list) (ty:type) (t:term).
       (T:bool) /\
       (IS_RESULT:result->bool)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((CONS:term#term->(term#term)list->(term#term)list)
        ((Var:(char)list->type->term) (x:(char)list) (ty:type),
         (Var:(char)list->type->term) (x:(char)list)
         ((TYPE_SUBST:(type#type)list->type->type)
          (tyin:(type#type)list)
         (ty:type)))
        (env:(term#term)list),
        (tyin:(type#type)list),
        (t:term)))
       ==> (MEASURE:((term#term)list#(type#type)list#term->num)->(term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)
           (\((env:(term#term)list),(tyin:(type#type)list),(t:term)).
                (sizeof:term->num) (t:term))
           ((CONS:term#term->(term#term)list->(term#term)list)
            ((Var:(char)list->type->term) (x:(char)list) (ty:type),
             (Var:(char)list->type->term) (x:(char)list)
             ((TYPE_SUBST:(type#type)list->type->type)
              (tyin:(type#type)list)
             (ty:type)))
            (env:(term#term)list),
            (tyin:(type#type)list),
            (t:term))
           ((env:(term#term)list),
            (tyin:(type#type)list),
            (Abs:(char)list->type->term->term) (x:(char)list) (ty:type)
            (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
       (tyin:(type#type)list) (x:(char)list) (ty:type) (t:term).
       (T:bool) /\
       ~(IS_RESULT:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x:(char)list) (ty:type),
          (Var:(char)list->type->term) (x:(char)list)
          ((TYPE_SUBST:(type#type)list->type->type)
           (tyin:(type#type)list)
          (ty:type)))
         (env:(term#term)list),
         (tyin:(type#type)list),
         (t:term)))
       ==> (MEASURE:((term#term)list#(type#type)list#term->num)->(term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)
           (\((env:(term#term)list),(tyin:(type#type)list),(t:term)).
                (sizeof:term->num) (t:term))
           ((CONS:term#term->(term#term)list->(term#term)list)
            ((Var:(char)list->type->term) (x:(char)list) (ty:type),
             (Var:(char)list->type->term) (x:(char)list)
             ((TYPE_SUBST:(type#type)list->type->type)
              (tyin:(type#type)list)
             (ty:type)))
            (env:(term#term)list),
            (tyin:(type#type)list),
            (t:term))
           ((env:(term#term)list),
            (tyin:(type#type)list),
            (Abs:(char)list->type->term->term) (x:(char)list) (ty:type)
            (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
       (tyin:(type#type)list) (x:(char)list) (ty:type) (t:term).
       ((T:bool) /\
        ~(IS_RESULT:result->bool)
         ((INST_CORE':(term#term)list#(type#type)list#term->result)
         ((CONS:term#term->(term#term)list->(term#term)list)
          ((Var:(char)list->type->term) (x:(char)list) (ty:type),
           (Var:(char)list->type->term) (x:(char)list)
           ((TYPE_SUBST:(type#type)list->type->type)
            (tyin:(type#type)list)
           (ty:type)))
          (env:(term#term)list),
          (tyin:(type#type)list),
          (t:term)))) /\
       ~ ~((CLASH:result->term)
           ((INST_CORE':(term#term)list#(type#type)list#term->result)
           ((CONS:term#term->(term#term)list->(term#term)list)
            ((Var:(char)list->type->term) (x:(char)list) (ty:type),
             (Var:(char)list->type->term) (x:(char)list)
             ((TYPE_SUBST:(type#type)list->type->type)
              (tyin:(type#type)list)
             (ty:type)))
            (env:(term#term)list),
            (tyin:(type#type)list),
            (t:term))) =
           (Var:(char)list->type->term) (x:(char)list)
           ((TYPE_SUBST:(type#type)list->type->type)
            (tyin:(type#type)list)
           (ty:type)))
       ==> (!(y:(term#term)list#(type#type)list#term).
                (MEASURE:((term#term)list#(type#type)list#term->num)->(term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)
                (\((env:(term#term)list),
                   (tyin:(type#type)list),
                   (t:term)).
                     (sizeof:term->num) (t:term))
                (y:(term#term)list#(type#type)list#term)
                ((env:(term#term)list),
                 (tyin:(type#type)list),
                 (Abs:(char)list->type->term->term)
                 ((VARIANT:term->(char)list->type->(char)list)
                  ((RESULT:result->term)
                  ((INST_CORE':(term#term)list#(type#type)list#term->result)
                  ([],(tyin:(type#type)list),(t:term))))
                  (x:(char)list)
                 ((TYPE_SUBST:(type#type)list->type->type)
                  (tyin:(type#type)list)
                 (ty:type)))
                 (ty:type)
                 ((VSUBST:(term#term)list->term->term)
                  [(Var:(char)list->type->term)
                   ((VARIANT:term->(char)list->type->(char)list)
                    ((RESULT:result->term)
                    ((INST_CORE':(term#term)list#(type#type)list#term->result)
                    ([],(tyin:(type#type)list),(t:term))))
                    (x:(char)list)
                   ((TYPE_SUBST:(type#type)list->type->type)
                    (tyin:(type#type)list)
                   (ty:type)))
                   (ty:type),
                   (Var:(char)list->type->term) (x:(char)list)
                   (ty:type)]
                 (t:term)))
                ==> (MEASURE:((term#term)list#(type#type)list#term->num)->(term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)
                    (\((env:(term#term)list),
                       (tyin:(type#type)list),
                       (t:term)).
                         (sizeof:term->num) (t:term))
                    (y:(term#term)list#(type#type)list#term)
                    ((env:(term#term)list),
                     (tyin:(type#type)list),
                     (Abs:(char)list->type->term->term) (x:(char)list)
                     (ty:type)
                     (t:term)))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
       (tyin:(type#type)list) (x:(char)list) (ty:type) (t:term).
       ((T:bool) /\
        ~(IS_RESULT:result->bool)
         ((INST_CORE':(term#term)list#(type#type)list#term->result)
         ((CONS:term#term->(term#term)list->(term#term)list)
          ((Var:(char)list->type->term) (x:(char)list) (ty:type),
           (Var:(char)list->type->term) (x:(char)list)
           ((TYPE_SUBST:(type#type)list->type->type)
            (tyin:(type#type)list)
           (ty:type)))
          (env:(term#term)list),
          (tyin:(type#type)list),
          (t:term)))) /\
       ~ ~((CLASH:result->term)
           ((INST_CORE':(term#term)list#(type#type)list#term->result)
           ((CONS:term#term->(term#term)list->(term#term)list)
            ((Var:(char)list->type->term) (x:(char)list) (ty:type),
             (Var:(char)list->type->term) (x:(char)list)
             ((TYPE_SUBST:(type#type)list->type->type)
              (tyin:(type#type)list)
             (ty:type)))
            (env:(term#term)list),
            (tyin:(type#type)list),
            (t:term))) =
           (Var:(char)list->type->term) (x:(char)list)
           ((TYPE_SUBST:(type#type)list->type->type)
            (tyin:(type#type)list)
           (ty:type)))
       ==> (MEASURE:((term#term)list#(type#type)list#term->num)->(term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)
           (\((env:(term#term)list),(tyin:(type#type)list),(t:term)).
                (sizeof:term->num) (t:term))
           ([],(tyin:(type#type)list),(t:term))
           ((env:(term#term)list),
            (tyin:(type#type)list),
            (Abs:(char)list->type->term->term) (x:(char)list) (ty:type)
            (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
       (tyin:(type#type)list) (x:(char)list) (ty:type) (t:term).
       ((T:bool) /\
        ~(IS_RESULT:result->bool)
         ((INST_CORE':(term#term)list#(type#type)list#term->result)
         ((CONS:term#term->(term#term)list->(term#term)list)
          ((Var:(char)list->type->term) (x:(char)list) (ty:type),
           (Var:(char)list->type->term) (x:(char)list)
           ((TYPE_SUBST:(type#type)list->type->type)
            (tyin:(type#type)list)
           (ty:type)))
          (env:(term#term)list),
          (tyin:(type#type)list),
          (t:term)))) /\
       ~((CLASH:result->term)
         ((INST_CORE':(term#term)list#(type#type)list#term->result)
         ((CONS:term#term->(term#term)list->(term#term)list)
          ((Var:(char)list->type->term) (x:(char)list) (ty:type),
           (Var:(char)list->type->term) (x:(char)list)
           ((TYPE_SUBST:(type#type)list->type->type)
            (tyin:(type#type)list)
           (ty:type)))
          (env:(term#term)list),
          (tyin:(type#type)list),
          (t:term))) =
         (Var:(char)list->type->term) (x:(char)list)
         ((TYPE_SUBST:(type#type)list->type->type)
          (tyin:(type#type)list)
         (ty:type)))
       ==> (!(y:(term#term)list#(type#type)list#term).
                (MEASURE:((term#term)list#(type#type)list#term->num)->(term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)
                (\((env:(term#term)list),
                   (tyin:(type#type)list),
                   (t:term)).
                     (sizeof:term->num) (t:term))
                (y:(term#term)list#(type#type)list#term)
                ((CONS:term#term->(term#term)list->(term#term)list)
                 ((Var:(char)list->type->term) (x:(char)list) (ty:type),
                  (Var:(char)list->type->term) (x:(char)list)
                  ((TYPE_SUBST:(type#type)list->type->type)
                   (tyin:(type#type)list)
                  (ty:type)))
                 (env:(term#term)list),
                 (tyin:(type#type)list),
                 (t:term))
                ==> (MEASURE:((term#term)list#(type#type)list#term->num)->(term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)
                    (\((env:(term#term)list),
                       (tyin:(type#type)list),
                       (t:term)).
                         (sizeof:term->num) (t:term))
                    (y:(term#term)list#(type#type)list#term)
                    ((env:(term#term)list),
                     (tyin:(type#type)list),
                     (Abs:(char)list->type->term->term) (x:(char)list)
                     (ty:type)
                     (t:term)))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (s:term) 
       (env:(term#term)list) (tyin:(type#type)list) (t:term).
       (T:bool) /\
       (IS_CLASH:result->bool)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((env:(term#term)list),(tyin:(type#type)list),(s:term)))
       ==> (!(y:(term#term)list#(type#type)list#term).
                (MEASURE:((term#term)list#(type#type)list#term->num)->(term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)
                (\((env:(term#term)list),
                   (tyin:(type#type)list),
                   (t:term)).
                     (sizeof:term->num) (t:term))
                (y:(term#term)list#(type#type)list#term)
                ((env:(term#term)list),(tyin:(type#type)list),(s:term))
                ==> (MEASURE:((term#term)list#(type#type)list#term->num)->(term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)
                    (\((env:(term#term)list),
                       (tyin:(type#type)list),
                       (t:term)).
                         (sizeof:term->num) (t:term))
                    (y:(term#term)list#(type#type)list#term)
                    ((env:(term#term)list),
                     (tyin:(type#type)list),
                     (Comb:term->term->term) (s:term) (t:term)))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (s:term) 
       (env:(term#term)list) (tyin:(type#type)list) (t:term).
       (T:bool) /\
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(s:term)))
       ==> (MEASURE:((term#term)list#(type#type)list#term->num)->(term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)
           (\((env:(term#term)list),(tyin:(type#type)list),(t:term)).
                (sizeof:term->num) (t:term))
           ((env:(term#term)list),(tyin:(type#type)list),(t:term))
           ((env:(term#term)list),
            (tyin:(type#type)list),
            (Comb:term->term->term) (s:term) (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (s:term) 
       (env:(term#term)list) (tyin:(type#type)list) (t:term).
       ((T:bool) /\
        ~(IS_CLASH:result->bool)
         ((INST_CORE':(term#term)list#(type#type)list#term->result)
         ((env:(term#term)list),(tyin:(type#type)list),(s:term)))) /\
       (IS_CLASH:result->bool)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((env:(term#term)list),(tyin:(type#type)list),(t:term)))
       ==> (!(y:(term#term)list#(type#type)list#term).
                (MEASURE:((term#term)list#(type#type)list#term->num)->(term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)
                (\((env:(term#term)list),
                   (tyin:(type#type)list),
                   (t:term)).
                     (sizeof:term->num) (t:term))
                (y:(term#term)list#(type#type)list#term)
                ((env:(term#term)list),(tyin:(type#type)list),(t:term))
                ==> (MEASURE:((term#term)list#(type#type)list#term->num)->(term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)
                    (\((env:(term#term)list),
                       (tyin:(type#type)list),
                       (t:term)).
                         (sizeof:term->num) (t:term))
                    (y:(term#term)list#(type#type)list#term)
                    ((env:(term#term)list),
                     (tyin:(type#type)list),
                     (Comb:term->term->term) (s:term) (t:term)))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (s:term) 
       (env:(term#term)list) (tyin:(type#type)list) (t:term).
       ((T:bool) /\
        ~(IS_CLASH:result->bool)
         ((INST_CORE':(term#term)list#(type#type)list#term->result)
         ((env:(term#term)list),(tyin:(type#type)list),(s:term)))) /\
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(t:term)))
       ==> (MEASURE:((term#term)list#(type#type)list#term->num)->(term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)
           (\((env:(term#term)list),(tyin:(type#type)list),(t:term)).
                (sizeof:term->num) (t:term))
           ((env:(term#term)list),(tyin:(type#type)list),(t:term))
           ((env:(term#term)list),
            (tyin:(type#type)list),
            (Comb:term->term->term) (s:term) (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) (s:term) 
       (env:(term#term)list) (tyin:(type#type)list) (t:term).
       ((T:bool) /\
        ~(IS_CLASH:result->bool)
         ((INST_CORE':(term#term)list#(type#type)list#term->result)
         ((env:(term#term)list),(tyin:(type#type)list),(s:term)))) /\
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(t:term)))
       ==> (MEASURE:((term#term)list#(type#type)list#term->num)->(term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)
           (\((env:(term#term)list),(tyin:(type#type)list),(t:term)).
                (sizeof:term->num) (t:term))
           ((env:(term#term)list),(tyin:(type#type)list),(s:term))
           ((env:(term#term)list),
            (tyin:(type#type)list),
            (Comb:term->term->term) (s:term) (t:term))) /\
  (!(env:(term#term)list) (tyin:(type#type)list) (x:(char)list) (ty:type) 
       (t:term).
       (T:bool)
       ==> (MEASURE:((term#term)list#(type#type)list#term->num)->(term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)
           (\((env:(term#term)list),(tyin:(type#type)list),(t:term)).
                (sizeof:term->num) (t:term))
           ((CONS:term#term->(term#term)list->(term#term)list)
            ((Var:(char)list->type->term) (x:(char)list) (ty:type),
             (Var:(char)list->type->term) (x:(char)list)
             ((TYPE_SUBST:(type#type)list->type->type)
              (tyin:(type#type)list)
             (ty:type)))
            (env:(term#term)list),
            (tyin:(type#type)list),
            (t:term))
           ((env:(term#term)list),
            (tyin:(type#type)list),
            (Abs:(char)list->type->term->term) (x:(char)list) (ty:type)
            (t:term))) /\
  (!(s:term) (env:(term#term)list) (tyin:(type#type)list) (t:term).
       (T:bool)
       ==> (MEASURE:((term#term)list#(type#type)list#term->num)->(term#term)list#(type#type)list#term->(term#term)list#(type#type)list#term->bool)
           (\((env:(term#term)list),(tyin:(type#type)list),(t:term)).
                (sizeof:term->num) (t:term))
           ((env:(term#term)list),(tyin:(type#type)list),(s:term))
           ((env:(term#term)list),
            (tyin:(type#type)list),
            (Comb:term->term->term) (s:term) (t:term))) [29]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF_MEASURE; MEASURE_LE; MEASURE]),28;
  ?v.
      WF v /\
      (!INST_CORE env tyin x ty t.
           T /\
           IS_RESULT
           (INST_CORE
           (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t))
           ==> v
               (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t)
               (env,tyin,Abs x ty t)) /\
      (!INST_CORE env tyin x ty t.
           T /\
           ~IS_RESULT
            (INST_CORE
            (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t))
           ==> v
               (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t)
               (env,tyin,Abs x ty t)) /\
      (!INST_CORE env tyin x ty t.
           (T /\
            ~IS_RESULT
             (INST_CORE
             (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t))) /\
           ~ ~(CLASH
               (INST_CORE
               (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t)) =
               Var x (TYPE_SUBST tyin ty))
           ==> (!y.
                    v y
                    (env,
                     tyin,
                     Abs
                     (VARIANT (RESULT (INST_CORE ([],tyin,t))) x
                     (TYPE_SUBST tyin ty))
                     ty
                     (VSUBST
                      [Var
                       (VARIANT (RESULT (INST_CORE ([],tyin,t))) x
                       (TYPE_SUBST tyin ty))
                       ty,
                       Var x ty]
                     t))
                    ==> v y (env,tyin,Abs x ty t))) /\
      (!INST_CORE env tyin x ty t.
           (T /\
            ~IS_RESULT
             (INST_CORE
             (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t))) /\
           ~ ~(CLASH
               (INST_CORE
               (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t)) =
               Var x (TYPE_SUBST tyin ty))
           ==> v ([],tyin,t) (env,tyin,Abs x ty t)) /\
      (!INST_CORE env tyin x ty t.
           (T /\
            ~IS_RESULT
             (INST_CORE
             (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t))) /\
           ~(CLASH
             (INST_CORE
             (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t)) =
             Var x (TYPE_SUBST tyin ty))
           ==> (!y.
                    v y
                    (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,
                     tyin,
                     t)
                    ==> v y (env,tyin,Abs x ty t))) /\
      (!INST_CORE s env tyin t.
           T /\ IS_CLASH (INST_CORE (env,tyin,s))
           ==> (!y. v y (env,tyin,s) ==> v y (env,tyin,Comb s t))) /\
      (!INST_CORE s env tyin t.
           T /\ ~IS_CLASH (INST_CORE (env,tyin,s))
           ==> v (env,tyin,t) (env,tyin,Comb s t)) /\
      (!INST_CORE s env tyin t.
           (T /\ ~IS_CLASH (INST_CORE (env,tyin,s))) /\
           IS_CLASH (INST_CORE (env,tyin,t))
           ==> (!y. v y (env,tyin,t) ==> v y (env,tyin,Comb s t))) /\
      (!INST_CORE s env tyin t.
           (T /\ ~IS_CLASH (INST_CORE (env,tyin,s))) /\
           ~IS_CLASH (INST_CORE (env,tyin,t))
           ==> v (env,tyin,t) (env,tyin,Comb s t)) /\
      (!INST_CORE s env tyin t.
           (T /\ ~IS_CLASH (INST_CORE (env,tyin,s))) /\
           ~IS_CLASH (INST_CORE (env,tyin,t))
           ==> v (env,tyin,s) (env,tyin,Comb s t)) /\
      (!env tyin x ty t.
           T
           ==> v
               (CONS (Var x ty,Var x (TYPE_SUBST tyin ty)) env,tyin,t)
               (env,tyin,Abs x ty t)) /\
      (!s env tyin t. T ==> v (env,tyin,s) (env,tyin,Comb s t)) [30]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term
     "MEASURE(\\(env:(term#term)list,tyin:(type#type)list,t).\n                        sizeof t)")),29;
qed
  by MIZ3_HOL_BRANCHES [] 1 (W
  (fun (asl, w) ->
     MATCH_MP_TAC (DISCH_ALL (pure_prove_recursive_function_exists w)))),30;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* So define it.                                                             *)
(* ------------------------------------------------------------------------- *)

let INST_CORE = new_specification ["INST_CORE"] INST_CORE_EXISTS;;

(* ------------------------------------------------------------------------- *)
(* And the overall function.                                                 *)
(* ------------------------------------------------------------------------- *)

let INST_DEF = new_definition
 `INST tyin tm = RESULT(INST_CORE [] tyin tm)`;;

(* ------------------------------------------------------------------------- *)
(* Various misc lemmas.                                                      *)
(* ------------------------------------------------------------------------- *)

let NOT_IS_RESULT = Miz3_inline.prove
 (`!r. ~(IS_RESULT r) <=> IS_CLASH r`,
  ("@binding:Model/syntax.ml:610:4:NOT_IS_RESULT:0", {miz|forall r. ~IS_RESULT r <=> IS_CLASH r
proof
  (forall a. ~IS_RESULT (Clash a) <=> IS_CLASH (Clash a)) /\
  (forall a. ~IS_RESULT (Result a) <=> IS_CLASH (Result a)) [sufficient] by REWRITE_TAC [IS_RESULT; IS_CLASH];
qed by MATCH_MP_TAC result_INDUCT, sufficient;
|miz}));;

let letlemma = Miz3_inline.prove
 (`(let x = t in P x) = P t`,
  ("@binding:Model/syntax.ml:614:4:letlemma:0", {miz|parameter P be ?176323->?176318;
parameter t be ?176323;
(let x = t in P x) = P t by REWRITE_TAC [LET_DEF; LET_END_DEF];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Put everything together into a deductive system.                          *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("|-",(11,"right"));;

let prove_RULES,proves_INDUCT,proves_CASES = new_inductive_definition
 `(!t. welltyped t ==> [] |- t === t) /\
  (!asl1 asl2 l m1 m2 r.
        asl1 |- l === m1 /\ asl2 |- m2 === r /\ ACONV m1 m2
        ==> TERM_UNION asl1 asl2 |- l === r) /\
  (!asl1 l1 r1 asl2 l2 r2.
        asl1 |- l1 === r1 /\ asl2 |- l2 === r2 /\ welltyped(Comb l1 l2)
        ==> TERM_UNION asl1 asl2 |- Comb l1 l2 === Comb r1 r2) /\
  (!asl x ty l r.
        ~(EX (VFREE_IN (Var x ty)) asl) /\ asl |- l === r
        ==> asl |- (Abs x ty l) === (Abs x ty r)) /\
  (!x ty t. welltyped t ==> [] |- Comb (Abs x ty t) (Var x ty) === t) /\
  (!p. p has_type Bool ==> [p] |- p) /\
  (!asl1 asl2 p q p'.
        asl1 |- p === q /\ asl2 |- p' /\ ACONV p p'
        ==> TERM_UNION asl1 asl2 |- q) /\
  (!asl1 asl2 c1 c2.
        asl1 |- c1 /\ asl2 |- c2
        ==> TERM_UNION (FILTER((~) o ACONV c2) asl1)
                       (FILTER((~) o ACONV c1) asl2)
               |- c1 === c2) /\
  (!tyin asl p. asl |- p ==> MAP (INST tyin) asl |- INST tyin p) /\
  (!ilist asl p.
      (!s s'. MEM (s',s) ilist ==> ?x ty. (s = Var x ty) /\ s' has_type ty) /\
      asl |- p ==> MAP (VSUBST ilist) asl |- VSUBST ilist p)`;;

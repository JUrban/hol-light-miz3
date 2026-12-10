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

let type_DISTINCT = (Miz3_inline.theorem "@binding:Model/syntax.ml:15:4:type_DISTINCT:0" {miz|(!(a:(char)list).
     ~((Tyvar:(char)list->type) (a:(char)list) = (Bool:type))) /\
(!(a:(char)list).
     ~((Tyvar:(char)list->type) (a:(char)list) = (Ind:type))) /\
(!(a:(char)list) (a0':type) (a1':type).
     ~((Tyvar:(char)list->type) (a:(char)list) =
       (Fun:type->type->type) (a0':type) (a1':type))) /\
~((Bool:type) = (Ind:type)) /\
(!(a0':type) (a1':type).
     ~((Bool:type) = (Fun:type->type->type) (a0':type) (a1':type))) /\
(!(a0':type) (a1':type).
     ~((Ind:type) = (Fun:type->type->type) (a0':type) (a1':type))) [1] by ACCEPT_TAC (distinctness "type");
|miz});;

let type_INJ = (Miz3_inline.theorem "@binding:Model/syntax.ml:17:4:type_INJ:0" {miz|(!(a:(char)list) (a':(char)list).
     ((Tyvar:(char)list->type) (a:(char)list) =
      (Tyvar:(char)list->type) (a':(char)list)) =
     (a:(char)list) =
     (a':(char)list)) /\
(!(a0:type) (a1:type) (a0':type) (a1':type).
     ((Fun:type->type->type) (a0:type) (a1:type) =
      (Fun:type->type->type) (a0':type) (a1':type)) =
     ((a0:type) = (a0':type) /\ (a1:type) = (a1':type))) [1] by ACCEPT_TAC (injectivity "type");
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

let term_DISTINCT = (Miz3_inline.theorem "@binding:Model/syntax.ml:36:4:term_DISTINCT:0" {miz|(!(a0:(char)list) (a1:type) (a':type).
     ~((Var:(char)list->type->term) (a0:(char)list) (a1:type) =
       (Equal:type->term) (a':type))) /\
(!(a0:(char)list) (a1:type) (a':type).
     ~((Var:(char)list->type->term) (a0:(char)list) (a1:type) =
       (Select:type->term) (a':type))) /\
(!(a0:(char)list) (a1:type) (a0':term) (a1':term).
     ~((Var:(char)list->type->term) (a0:(char)list) (a1:type) =
       (Comb:term->term->term) (a0':term) (a1':term))) /\
(!(a0:(char)list) (a1:type) (a0':(char)list) (a1':type) (a2':term).
     ~((Var:(char)list->type->term) (a0:(char)list) (a1:type) =
       (Abs:(char)list->type->term->term) (a0':(char)list) (a1':type)
       (a2':term))) /\
(!(a:type) (a':type).
     ~((Equal:type->term) (a:type) = (Select:type->term) (a':type))) /\
(!(a:type) (a0':term) (a1':term).
     ~((Equal:type->term) (a:type) =
       (Comb:term->term->term) (a0':term) (a1':term))) /\
(!(a:type) (a0':(char)list) (a1':type) (a2':term).
     ~((Equal:type->term) (a:type) =
       (Abs:(char)list->type->term->term) (a0':(char)list) (a1':type)
       (a2':term))) /\
(!(a:type) (a0':term) (a1':term).
     ~((Select:type->term) (a:type) =
       (Comb:term->term->term) (a0':term) (a1':term))) /\
(!(a:type) (a0':(char)list) (a1':type) (a2':term).
     ~((Select:type->term) (a:type) =
       (Abs:(char)list->type->term->term) (a0':(char)list) (a1':type)
       (a2':term))) /\
(!(a0:term) (a1:term) (a0':(char)list) (a1':type) (a2':term).
     ~((Comb:term->term->term) (a0:term) (a1:term) =
       (Abs:(char)list->type->term->term) (a0':(char)list) (a1':type)
       (a2':term))) [1] by ACCEPT_TAC (distinctness "term");
|miz});;

let term_INJ = (Miz3_inline.theorem "@binding:Model/syntax.ml:38:4:term_INJ:0" {miz|(!(a0:(char)list) (a1:type) (a0':(char)list) (a1':type).
     ((Var:(char)list->type->term) (a0:(char)list) (a1:type) =
      (Var:(char)list->type->term) (a0':(char)list) (a1':type)) =
     ((a0:(char)list) = (a0':(char)list) /\ (a1:type) = (a1':type))) /\
(!(a:type) (a':type).
     ((Equal:type->term) (a:type) = (Equal:type->term) (a':type)) =
     (a:type) =
     (a':type)) /\
(!(a:type) (a':type).
     ((Select:type->term) (a:type) = (Select:type->term) (a':type)) =
     (a:type) =
     (a':type)) /\
(!(a0:term) (a1:term) (a0':term) (a1':term).
     ((Comb:term->term->term) (a0:term) (a1:term) =
      (Comb:term->term->term) (a0':term) (a1':term)) =
     ((a0:term) = (a0':term) /\ (a1:term) = (a1':term))) /\
(!(a0:(char)list) (a1:type) (a2:term) (a0':(char)list) (a1':type) (a2':term).
     ((Abs:(char)list->type->term->term) (a0:(char)list) (a1:type)
      (a2:term) =
      (Abs:(char)list->type->term->term) (a0':(char)list) (a1':type)
      (a2':term)) =
     ((a0:(char)list) = (a0':(char)list) /\
      (a1:type) = (a1':type) /\
      (a2:term) = (a2':term))) [1] by ACCEPT_TAC (injectivity "term");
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
  ("@binding:Model/syntax.ml:64:4:WELLTYPED_LEMMA:0", {miz|!(tm:term) (ty:type).
    (tm:term) has_type (ty:type)
    ==> (typeof:term->type) (tm:term) = (ty:type) [1]
proof
  (!(n:(char)list) (ty:type).
       (typeof:term->type)
       ((Var:(char)list->type->term) (n:(char)list) (ty:type)) =
       (ty:type)) /\
  (!(ty:type).
       (typeof:term->type) ((Equal:type->term) (ty:type)) =
       (Fun:type->type->type) (ty:type)
       ((Fun:type->type->type) (ty:type) (Bool:type))) /\
  (!(ty:type).
       (typeof:term->type) ((Select:type->term) (ty:type)) =
       (Fun:type->type->type)
       ((Fun:type->type->type) (ty:type) (Bool:type))
       (ty:type)) /\
  (!(s:term) (t:term) (dty:type) (rty:type).
       (typeof:term->type) (s:term) =
       (Fun:type->type->type) (dty:type) (rty:type) /\
       (typeof:term->type) (t:term) = (dty:type)
       ==> (typeof:term->type)
           ((Comb:term->term->term) (s:term) (t:term)) =
           (rty:type)) /\
  (!(n:(char)list) (dty:type) (t:term) (rty:type).
       (typeof:term->type) (t:term) = (rty:type)
       ==> (typeof:term->type)
           ((Abs:(char)list->type->term->term) (n:(char)list)
            (dty:type)
           (t:term)) =
           (Fun:type->type->type) (dty:type) (rty:type)) [2]
    by SIMP_TAC [typeof; has_type_RULES; codomain];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC has_type_INDUCT),2;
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
  ("@binding:Model/syntax.ml:73:4:WELLTYPED_CLAUSES:0", {miz|(!(n:(char)list) (ty:type).
     (welltyped:term->bool)
     ((Var:(char)list->type->term) (n:(char)list) (ty:type))) /\
(!(ty:type). (welltyped:term->bool) ((Equal:type->term) (ty:type))) /\
(!(ty:type). (welltyped:term->bool) ((Select:type->term) (ty:type))) /\
(!(s:term) (t:term).
     (welltyped:term->bool) ((Comb:term->term->term) (s:term) (t:term)) =
     ((welltyped:term->bool) (s:term) /\
      (welltyped:term->bool) (t:term) /\
      (?(rty:type).
           (typeof:term->type) (s:term) =
           (Fun:type->type->type) ((typeof:term->type) (t:term))
           (rty:type)))) /\
(!(n:(char)list) (ty:type) (t:term).
     (welltyped:term->bool)
     ((Abs:(char)list->type->term->term) (n:(char)list) (ty:type)
     (t:term)) =
     (welltyped:term->bool) (t:term)) [1]
proof
  !(n:(char)list) (ty:type).
      (welltyped:term->bool)
      ((Var:(char)list->type->term) (n:(char)list) (ty:type)) [2]
  proof
    let n be (char)list;
    let ty be type;
    ?(ty':type) (n':(char)list).
    (n:(char)list) = (n':(char)list) /\ (ty:type) = (ty':type) [3]
      by MESON_TAC [WELLTYPED; WELLTYPED_LEMMA];
    ?(ty':type).
        (?(n':(char)list).
             (Var:(char)list->type->term) (n:(char)list) (ty:type) =
             (Var:(char)list->type->term) (n':(char)list) (ty':type)) \/
        (?(ty'':type).
             (Var:(char)list->type->term) (n:(char)list) (ty:type) =
             (Equal:type->term) (ty'':type) /\
             (ty':type) =
             (Fun:type->type->type) (ty'':type)
             ((Fun:type->type->type) (ty'':type) (Bool:type))) \/
        (?(ty'':type).
             (Var:(char)list->type->term) (n:(char)list) (ty:type) =
             (Select:type->term) (ty'':type) /\
             (ty':type) =
             (Fun:type->type->type)
             ((Fun:type->type->type) (ty'':type) (Bool:type))
             (ty'':type)) \/
        (?(s:term) (t:term) (dty:type).
             (Var:(char)list->type->term) (n:(char)list) (ty:type) =
             (Comb:term->term->term) (s:term) (t:term) /\
             (s:term) has_type
             (Fun:type->type->type) (dty:type) (ty':type) /\
             (t:term) has_type (dty:type)) \/
        (?(n':(char)list) (dty:type) (t:term) (rty:type).
             (Var:(char)list->type->term) (n:(char)list) (ty:type) =
             (Abs:(char)list->type->term->term) (n':(char)list)
             (dty:type)
             (t:term) /\
             (ty':type) = (Fun:type->type->type) (dty:type) (rty:type) /\
             (t:term) has_type (rty:type)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_INJ; term_DISTINCT]),3;
    ?(ty':type).
        (Var:(char)list->type->term) (n:(char)list) (ty:type) has_type
        (ty':type) [5] by MIZ3_HOL_BRANCHES [] 1 (orelse_ (GEN_REWRITE_TAC BINDER_CONV [has_type_CASES])
  (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [has_type_CASES])),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [welltyped]),5;
  !(ty:type). (welltyped:term->bool) ((Equal:type->term) (ty:type)) [6]
  proof
    let ty be type;
    ?(ty':type) (ty'':type).
        (ty:type) = (ty'':type) /\
        (ty':type) =
        (Fun:type->type->type) (ty'':type)
        ((Fun:type->type->type) (ty'':type) (Bool:type)) [7]
      from MESON_TAC [WELLTYPED; WELLTYPED_LEMMA];
    ?(ty':type).
        (?(n:(char)list).
             (Equal:type->term) (ty:type) =
             (Var:(char)list->type->term) (n:(char)list) (ty':type)) \/
        (?(ty'':type).
             (Equal:type->term) (ty:type) =
             (Equal:type->term) (ty'':type) /\
             (ty':type) =
             (Fun:type->type->type) (ty'':type)
             ((Fun:type->type->type) (ty'':type) (Bool:type))) \/
        (?(ty'':type).
             (Equal:type->term) (ty:type) =
             (Select:type->term) (ty'':type) /\
             (ty':type) =
             (Fun:type->type->type)
             ((Fun:type->type->type) (ty'':type) (Bool:type))
             (ty'':type)) \/
        (?(s:term) (t:term) (dty:type).
             (Equal:type->term) (ty:type) =
             (Comb:term->term->term) (s:term) (t:term) /\
             (s:term) has_type
             (Fun:type->type->type) (dty:type) (ty':type) /\
             (t:term) has_type (dty:type)) \/
        (?(n:(char)list) (dty:type) (t:term) (rty:type).
             (Equal:type->term) (ty:type) =
             (Abs:(char)list->type->term->term) (n:(char)list)
             (dty:type)
             (t:term) /\
             (ty':type) = (Fun:type->type->type) (dty:type) (rty:type) /\
             (t:term) has_type (rty:type)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_INJ; term_DISTINCT]),7;
    ?(ty':type). (Equal:type->term) (ty:type) has_type (ty':type) [9] by MIZ3_HOL_BRANCHES [] 1 (orelse_ (GEN_REWRITE_TAC BINDER_CONV [has_type_CASES])
  (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [has_type_CASES])),8;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [welltyped]),9;
  !(ty:type). (welltyped:term->bool) ((Select:type->term) (ty:type)) [10]
  proof
    let ty be type;
    ?(ty':type) (ty'':type).
        (ty:type) = (ty'':type) /\
        (ty':type) =
        (Fun:type->type->type)
        ((Fun:type->type->type) (ty'':type) (Bool:type))
        (ty'':type) [11] from MESON_TAC [WELLTYPED; WELLTYPED_LEMMA];
    ?(ty':type).
        (?(n:(char)list).
             (Select:type->term) (ty:type) =
             (Var:(char)list->type->term) (n:(char)list) (ty':type)) \/
        (?(ty'':type).
             (Select:type->term) (ty:type) =
             (Equal:type->term) (ty'':type) /\
             (ty':type) =
             (Fun:type->type->type) (ty'':type)
             ((Fun:type->type->type) (ty'':type) (Bool:type))) \/
        (?(ty'':type).
             (Select:type->term) (ty:type) =
             (Select:type->term) (ty'':type) /\
             (ty':type) =
             (Fun:type->type->type)
             ((Fun:type->type->type) (ty'':type) (Bool:type))
             (ty'':type)) \/
        (?(s:term) (t:term) (dty:type).
             (Select:type->term) (ty:type) =
             (Comb:term->term->term) (s:term) (t:term) /\
             (s:term) has_type
             (Fun:type->type->type) (dty:type) (ty':type) /\
             (t:term) has_type (dty:type)) \/
        (?(n:(char)list) (dty:type) (t:term) (rty:type).
             (Select:type->term) (ty:type) =
             (Abs:(char)list->type->term->term) (n:(char)list)
             (dty:type)
             (t:term) /\
             (ty':type) = (Fun:type->type->type) (dty:type) (rty:type) /\
             (t:term) has_type (rty:type)) [12]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_INJ; term_DISTINCT]),11;
    ?(ty':type). (Select:type->term) (ty:type) has_type (ty':type) [13] by MIZ3_HOL_BRANCHES [] 1 (orelse_ (GEN_REWRITE_TAC BINDER_CONV [has_type_CASES])
  (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [has_type_CASES])),12;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [welltyped]),13;
  !(s:term) (t:term).
      (welltyped:term->bool)
      ((Comb:term->term->term) (s:term) (t:term)) =
      ((welltyped:term->bool) (s:term) /\
       (welltyped:term->bool) (t:term) /\
       (?(rty:type).
            (typeof:term->type) (s:term) =
            (Fun:type->type->type) ((typeof:term->type) (t:term))
            (rty:type))) [14]
  proof
    let s t be term;
    (?(ty:type) (s':term) (t':term) (dty:type).
         ((s:term) = (s':term) /\ (t:term) = (t':term)) /\
         (s':term) has_type (Fun:type->type->type) (dty:type) (ty:type) /\
         (t':term) has_type (dty:type)) =
    ((?(ty:type). (s:term) has_type (ty:type)) /\
     (?(ty:type). (t:term) has_type (ty:type)) /\
     (?(rty:type).
          (typeof:term->type) (s:term) =
          (Fun:type->type->type) ((typeof:term->type) (t:term))
          (rty:type))) [15] from MESON_TAC [WELLTYPED; WELLTYPED_LEMMA];
    (?(ty:type).
         (?(n:(char)list).
              (Comb:term->term->term) (s:term) (t:term) =
              (Var:(char)list->type->term) (n:(char)list) (ty:type)) \/
         (?(ty':type).
              (Comb:term->term->term) (s:term) (t:term) =
              (Equal:type->term) (ty':type) /\
              (ty:type) =
              (Fun:type->type->type) (ty':type)
              ((Fun:type->type->type) (ty':type) (Bool:type))) \/
         (?(ty':type).
              (Comb:term->term->term) (s:term) (t:term) =
              (Select:type->term) (ty':type) /\
              (ty:type) =
              (Fun:type->type->type)
              ((Fun:type->type->type) (ty':type) (Bool:type))
              (ty':type)) \/
         (?(s':term) (t':term) (dty:type).
              (Comb:term->term->term) (s:term) (t:term) =
              (Comb:term->term->term) (s':term) (t':term) /\
              (s':term) has_type
              (Fun:type->type->type) (dty:type) (ty:type) /\
              (t':term) has_type (dty:type)) \/
         (?(n:(char)list) (dty:type) (t':term) (rty:type).
              (Comb:term->term->term) (s:term) (t:term) =
              (Abs:(char)list->type->term->term) (n:(char)list)
              (dty:type)
              (t':term) /\
              (ty:type) = (Fun:type->type->type) (dty:type) (rty:type) /\
              (t':term) has_type (rty:type))) =
    ((?(ty:type). (s:term) has_type (ty:type)) /\
     (?(ty:type). (t:term) has_type (ty:type)) /\
     (?(rty:type).
          (typeof:term->type) (s:term) =
          (Fun:type->type->type) ((typeof:term->type) (t:term))
          (rty:type))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_INJ; term_DISTINCT]),15;
    (?(ty:type).
         (Comb:term->term->term) (s:term) (t:term) has_type (ty:type)) =
    ((?(ty:type). (s:term) has_type (ty:type)) /\
     (?(ty:type). (t:term) has_type (ty:type)) /\
     (?(rty:type).
          (typeof:term->type) (s:term) =
          (Fun:type->type->type) ((typeof:term->type) (t:term))
          (rty:type))) [17] by MIZ3_HOL_BRANCHES [] 1 (orelse_ (GEN_REWRITE_TAC BINDER_CONV [has_type_CASES])
  (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [has_type_CASES])),16;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [welltyped]),17;
  !(n:(char)list) (ty:type) (t:term).
      (welltyped:term->bool)
      ((Abs:(char)list->type->term->term) (n:(char)list) (ty:type)
      (t:term)) =
      (welltyped:term->bool) (t:term) [18]
  proof
    let n be (char)list;
    let ty be type;
    let t be term;
    (?(ty':type) (n':(char)list) (dty:type) (t':term) (rty:type).
         ((n:(char)list) = (n':(char)list) /\
          (ty:type) = (dty:type) /\
          (t:term) = (t':term)) /\
         (ty':type) = (Fun:type->type->type) (dty:type) (rty:type) /\
         (t':term) has_type (rty:type)) =
    (?(ty:type). (t:term) has_type (ty:type)) [19]
      from MESON_TAC [WELLTYPED; WELLTYPED_LEMMA];
    (?(ty':type).
         (?(n':(char)list).
              (Abs:(char)list->type->term->term) (n:(char)list)
              (ty:type)
              (t:term) =
              (Var:(char)list->type->term) (n':(char)list) (ty':type)) \/
         (?(ty'':type).
              (Abs:(char)list->type->term->term) (n:(char)list)
              (ty:type)
              (t:term) =
              (Equal:type->term) (ty'':type) /\
              (ty':type) =
              (Fun:type->type->type) (ty'':type)
              ((Fun:type->type->type) (ty'':type) (Bool:type))) \/
         (?(ty'':type).
              (Abs:(char)list->type->term->term) (n:(char)list)
              (ty:type)
              (t:term) =
              (Select:type->term) (ty'':type) /\
              (ty':type) =
              (Fun:type->type->type)
              ((Fun:type->type->type) (ty'':type) (Bool:type))
              (ty'':type)) \/
         (?(s:term) (t':term) (dty:type).
              (Abs:(char)list->type->term->term) (n:(char)list)
              (ty:type)
              (t:term) =
              (Comb:term->term->term) (s:term) (t':term) /\
              (s:term) has_type
              (Fun:type->type->type) (dty:type) (ty':type) /\
              (t':term) has_type (dty:type)) \/
         (?(n':(char)list) (dty:type) (t':term) (rty:type).
              (Abs:(char)list->type->term->term) (n:(char)list)
              (ty:type)
              (t:term) =
              (Abs:(char)list->type->term->term) (n':(char)list)
              (dty:type)
              (t':term) /\
              (ty':type) = (Fun:type->type->type) (dty:type) (rty:type) /\
              (t':term) has_type (rty:type))) =
    (?(ty:type). (t:term) has_type (ty:type)) [20]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_INJ; term_DISTINCT]),19;
    (?(ty':type).
         (Abs:(char)list->type->term->term) (n:(char)list) (ty:type)
         (t:term) has_type
         (ty':type)) =
    (?(ty:type). (t:term) has_type (ty:type)) [21] by MIZ3_HOL_BRANCHES [] 1 (orelse_ (GEN_REWRITE_TAC BINDER_CONV [has_type_CASES])
  (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [has_type_CASES])),20;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [welltyped]),21;
qed by MIZ3_HOL_BRANCHES [] 5 (REPEAT STRIP_TAC),2,6,10,14,18;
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
  ("@binding:Model/syntax.ml:96:4:EQUATION_HAS_TYPE_BOOL:0", {miz|!(s:term) (t:term).
    ((s:term) === (t:term) has_type (Bool:type)) =
    ((welltyped:term->bool) (s:term) /\
     (welltyped:term->bool) (t:term) /\
     (typeof:term->type) (s:term) = (typeof:term->type) (t:term)) [1]
proof
  !(s:term) (t:term).
      (?(dty:type).
           (Comb:term->term->term)
           ((Equal:type->term) ((typeof:term->type) (s:term)))
           (s:term) has_type
           (Fun:type->type->type) (dty:type) (Bool:type) /\
           (t:term) has_type (dty:type)) =
      ((welltyped:term->bool) (s:term) /\
       (welltyped:term->bool) (t:term) /\
       (typeof:term->type) (s:term) = (typeof:term->type) (t:term)) [2]
  proof
    let s t be term;
    (?(dty:type).
     (?(dty':type).
          (?(ty:type).
               (typeof:term->type) (s:term) = (ty:type) /\
               (dty':type) = (ty:type) /\
               (dty:type) = (ty:type)) /\
          (s:term) has_type (dty':type)) /\
     (t:term) has_type (dty:type)) =
    ((welltyped:term->bool) (s:term) /\
    (welltyped:term->bool) (t:term) /\
    (typeof:term->type) (s:term) = (typeof:term->type) (t:term)) [3]
      by MESON_TAC [WELLTYPED; WELLTYPED_LEMMA];
    (?(dty:type).
         (?(dty':type).
              ((?(n:(char)list).
                    (Equal:type->term) ((typeof:term->type) (s:term)) =
                    (Var:(char)list->type->term) (n:(char)list)
                    ((Fun:type->type->type) (dty':type)
                    ((Fun:type->type->type) (dty:type) (Bool:type)))) \/
               (?(ty:type).
                    (Equal:type->term) ((typeof:term->type) (s:term)) =
                    (Equal:type->term) (ty:type) /\
                    (Fun:type->type->type) (dty':type)
                    ((Fun:type->type->type) (dty:type) (Bool:type)) =
                    (Fun:type->type->type) (ty:type)
                    ((Fun:type->type->type) (ty:type) (Bool:type))) \/
               (?(ty:type).
                    (Equal:type->term) ((typeof:term->type) (s:term)) =
                    (Select:type->term) (ty:type) /\
                    (Fun:type->type->type) (dty':type)
                    ((Fun:type->type->type) (dty:type) (Bool:type)) =
                    (Fun:type->type->type)
                    ((Fun:type->type->type) (ty:type) (Bool:type))
                    (ty:type)) \/
               (?(s':term) (t:term) (dty'':type).
                    (Equal:type->term) ((typeof:term->type) (s:term)) =
                    (Comb:term->term->term) (s':term) (t:term) /\
                    (s':term) has_type
                    (Fun:type->type->type) (dty'':type)
                    ((Fun:type->type->type) (dty':type)
                    ((Fun:type->type->type) (dty:type) (Bool:type))) /\
                    (t:term) has_type (dty'':type)) \/
               (?(n:(char)list) (dty'':type) (t:term) (rty:type).
                    (Equal:type->term) ((typeof:term->type) (s:term)) =
                    (Abs:(char)list->type->term->term) (n:(char)list)
                    (dty'':type)
                    (t:term) /\
                    (Fun:type->type->type) (dty':type)
                    ((Fun:type->type->type) (dty:type) (Bool:type)) =
                    (Fun:type->type->type) (dty'':type) (rty:type) /\
                    (t:term) has_type (rty:type))) /\
              (s:term) has_type (dty':type)) /\
         (t:term) has_type (dty:type)) =
    ((welltyped:term->bool) (s:term) /\
     (welltyped:term->bool) (t:term) /\
     (typeof:term->type) (s:term) = (typeof:term->type) (t:term)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_DISTINCT; term_INJ; type_INJ]),3;
    (?(dty:type).
         (?(dty':type).
              (Equal:type->term) ((typeof:term->type) (s:term)) has_type
              (Fun:type->type->type) (dty':type)
              ((Fun:type->type->type) (dty:type) (Bool:type)) /\
              (s:term) has_type (dty':type)) /\
         (t:term) has_type (dty:type)) =
    ((welltyped:term->bool) (s:term) /\
     (welltyped:term->bool) (t:term) /\
     (typeof:term->type) (s:term) = (typeof:term->type) (t:term)) [5] by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV (funpow 2 ((o) BINDER_CONV LAND_CONV)))
  [has_type_CASES]),4;
    (?(dty:type).
         (?(s':term).
              (Equal:type->term) ((typeof:term->type) (s:term)) =
              (s':term) /\
              (?(t:term).
                   (s:term) = (t:term) /\
                   (?(dty':type).
                        (s':term) has_type
                        (Fun:type->type->type) (dty':type)
                        ((Fun:type->type->type) (dty:type) (Bool:type)) /\
                        (t:term) has_type (dty':type)))) /\
         (t:term) has_type (dty:type)) =
    ((welltyped:term->bool) (s:term) /\
     (welltyped:term->bool) (t:term) /\
     (typeof:term->type) (s:term) = (typeof:term->type) (t:term)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNWIND_THM1]),5;
    (?(dty:type).
         (?(s':term) (t:term) (dty':type).
              ((Equal:type->term) ((typeof:term->type) (s:term)) =
               (s':term) /\
               (s:term) = (t:term)) /\
              (s':term) has_type
              (Fun:type->type->type) (dty':type)
              ((Fun:type->type->type) (dty:type) (Bool:type)) /\
              (t:term) has_type (dty':type)) /\
         (t:term) has_type (dty:type)) =
    ((welltyped:term->bool) (s:term) /\
     (welltyped:term->bool) (t:term) /\
     (typeof:term->type) (s:term) = (typeof:term->type) (t:term)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM]),6;
    (?(dty:type).
         ((?(n:(char)list).
               (Comb:term->term->term)
               ((Equal:type->term) ((typeof:term->type) (s:term)))
               (s:term) =
               (Var:(char)list->type->term) (n:(char)list)
               ((Fun:type->type->type) (dty:type) (Bool:type))) \/
          (?(ty:type).
               (Comb:term->term->term)
               ((Equal:type->term) ((typeof:term->type) (s:term)))
               (s:term) =
               (Equal:type->term) (ty:type) /\
               (Fun:type->type->type) (dty:type) (Bool:type) =
               (Fun:type->type->type) (ty:type)
               ((Fun:type->type->type) (ty:type) (Bool:type))) \/
          (?(ty:type).
               (Comb:term->term->term)
               ((Equal:type->term) ((typeof:term->type) (s:term)))
               (s:term) =
               (Select:type->term) (ty:type) /\
               (Fun:type->type->type) (dty:type) (Bool:type) =
               (Fun:type->type->type)
               ((Fun:type->type->type) (ty:type) (Bool:type))
               (ty:type)) \/
          (?(s':term) (t:term) (dty':type).
               (Comb:term->term->term)
               ((Equal:type->term) ((typeof:term->type) (s:term)))
               (s:term) =
               (Comb:term->term->term) (s':term) (t:term) /\
               (s':term) has_type
               (Fun:type->type->type) (dty':type)
               ((Fun:type->type->type) (dty:type) (Bool:type)) /\
               (t:term) has_type (dty':type)) \/
          (?(n:(char)list) (dty':type) (t:term) (rty:type).
               (Comb:term->term->term)
               ((Equal:type->term) ((typeof:term->type) (s:term)))
               (s:term) =
               (Abs:(char)list->type->term->term) (n:(char)list)
               (dty':type)
               (t:term) /\
               (Fun:type->type->type) (dty:type) (Bool:type) =
               (Fun:type->type->type) (dty':type) (rty:type) /\
               (t:term) has_type (rty:type))) /\
         (t:term) has_type (dty:type)) =
    ((welltyped:term->bool) (s:term) /\
     (welltyped:term->bool) (t:term) /\
     (typeof:term->type) (s:term) = (typeof:term->type) (t:term)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_DISTINCT; term_INJ]),7;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV BINDER_CONV) LAND_CONV) [has_type_CASES]),8;
  !(s:term) (t:term).
      (?(s':term).
           (Comb:term->term->term)
           ((Equal:type->term) ((typeof:term->type) (s:term)))
           (s:term) =
           (s':term) /\
           (?(t':term).
                (t:term) = (t':term) /\
                (?(dty:type).
                     (s':term) has_type
                     (Fun:type->type->type) (dty:type) (Bool:type) /\
                     (t':term) has_type (dty:type)))) =
      ((welltyped:term->bool) (s:term) /\
       (welltyped:term->bool) (t:term) /\
       (typeof:term->type) (s:term) = (typeof:term->type) (t:term)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNWIND_THM1]),2;
  !(s:term) (t:term).
      (?(s':term) (t':term) (dty:type).
           ((Comb:term->term->term)
            ((Equal:type->term) ((typeof:term->type) (s:term)))
            (s:term) =
            (s':term) /\
            (t:term) = (t':term)) /\
           (s':term) has_type
           (Fun:type->type->type) (dty:type) (Bool:type) /\
           (t':term) has_type (dty:type)) =
      ((welltyped:term->bool) (s:term) /\
       (welltyped:term->bool) (t:term) /\
       (typeof:term->type) (s:term) = (typeof:term->type) (t:term)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM]),9;
  !(s:term) (t:term).
      ((?(n:(char)list).
            (Comb:term->term->term)
            ((Comb:term->term->term)
             ((Equal:type->term) ((typeof:term->type) (s:term)))
            (s:term))
            (t:term) =
            (Var:(char)list->type->term) (n:(char)list) (Bool:type)) \/
       (?(ty:type).
            (Comb:term->term->term)
            ((Comb:term->term->term)
             ((Equal:type->term) ((typeof:term->type) (s:term)))
            (s:term))
            (t:term) =
            (Equal:type->term) (ty:type) /\
            (Bool:type) =
            (Fun:type->type->type) (ty:type)
            ((Fun:type->type->type) (ty:type) (Bool:type))) \/
       (?(ty:type).
            (Comb:term->term->term)
            ((Comb:term->term->term)
             ((Equal:type->term) ((typeof:term->type) (s:term)))
            (s:term))
            (t:term) =
            (Select:type->term) (ty:type) /\
            (Bool:type) =
            (Fun:type->type->type)
            ((Fun:type->type->type) (ty:type) (Bool:type))
            (ty:type)) \/
       (?(s':term) (t':term) (dty:type).
            (Comb:term->term->term)
            ((Comb:term->term->term)
             ((Equal:type->term) ((typeof:term->type) (s:term)))
            (s:term))
            (t:term) =
            (Comb:term->term->term) (s':term) (t':term) /\
            (s':term) has_type
            (Fun:type->type->type) (dty:type) (Bool:type) /\
            (t':term) has_type (dty:type)) \/
       (?(n:(char)list) (dty:type) (t':term) (rty:type).
            (Comb:term->term->term)
            ((Comb:term->term->term)
             ((Equal:type->term) ((typeof:term->type) (s:term)))
            (s:term))
            (t:term) =
            (Abs:(char)list->type->term->term) (n:(char)list)
            (dty:type)
            (t':term) /\
            (Bool:type) = (Fun:type->type->type) (dty:type) (rty:type) /\
            (t':term) has_type (rty:type))) =
      ((welltyped:term->bool) (s:term) /\
       (welltyped:term->bool) (t:term) /\
       (typeof:term->type) (s:term) = (typeof:term->type) (t:term)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_DISTINCT; term_INJ]),10;
  !(s:term) (t:term).
      ((Comb:term->term->term)
       ((Comb:term->term->term)
        ((Equal:type->term) ((typeof:term->type) (s:term)))
       (s:term))
       (t:term) has_type
       (Bool:type)) =
      ((welltyped:term->bool) (s:term) /\
       (welltyped:term->bool) (t:term) /\
       (typeof:term->type) (s:term) = (typeof:term->type) (t:term)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [has_type_CASES]),11;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [equation]),12;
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
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
 (Var:(char)list->type->term) (x2:(char)list) (ty2:type)) =
(ALPHAVARS:(term#term)list->term#term->bool) (env:(term#term)list)
((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
 (Var:(char)list->type->term) (x2:(char)list) (ty2:type)) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
 (Equal:type->term) (ty2:type)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
 (Select:type->term) (ty2:type)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
 (Comb:term->term->term) (l2:term) (r2:term)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
 (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
 (t2:term)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Equal:type->term) (ty1:type),
 (Var:(char)list->type->term) (x2:(char)list) (ty2:type)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Equal:type->term) (ty1:type),(Equal:type->term) (ty2:type)) =
(ty1:type) =
(ty2:type) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Equal:type->term) (ty1:type),(Select:type->term) (ty2:type)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Equal:type->term) (ty1:type),
 (Comb:term->term->term) (l2:term) (r2:term)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Equal:type->term) (ty1:type),
 (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
 (t2:term)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Select:type->term) (ty1:type),
 (Var:(char)list->type->term) (x2:(char)list) (ty2:type)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Select:type->term) (ty1:type),(Equal:type->term) (ty2:type)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Select:type->term) (ty1:type),(Select:type->term) (ty2:type)) =
(ty1:type) =
(ty2:type) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Select:type->term) (ty1:type),
 (Comb:term->term->term) (l2:term) (r2:term)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Select:type->term) (ty1:type),
 (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
 (t2:term)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Comb:term->term->term) (l1:term) (r1:term),
 (Var:(char)list->type->term) (x2:(char)list) (ty2:type)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Comb:term->term->term) (l1:term) (r1:term),
 (Equal:type->term) (ty2:type)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Comb:term->term->term) (l1:term) (r1:term),
 (Select:type->term) (ty2:type)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Comb:term->term->term) (l1:term) (r1:term),
 (Comb:term->term->term) (l2:term) (r2:term)) =
((RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
 ((l1:term),(l2:term)) /\
 (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
 ((r1:term),(r2:term))) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Comb:term->term->term) (l1:term) (r1:term),
 (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
 (t2:term)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
 (t1:term),
 (Var:(char)list->type->term) (x2:(char)list) (ty2:type)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
 (t1:term),
 (Equal:type->term) (ty2:type)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
 (t1:term),
 (Select:type->term) (ty2:type)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
 (t1:term),
 (Comb:term->term->term) (l2:term) (r2:term)) =
(F:bool) /\
(RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
((Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
 (t1:term),
 (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
 (t2:term)) =
((ty1:type) = (ty2:type) /\
 (RACONV:(term#term)list->term#term->bool)
 ((CONS:term#term->(term#term)list->(term#term)list)
  ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
   (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
 (env:(term#term)list))
 ((t1:term),(t2:term))) [1]
proof
  (?(x1':(char)list) (ty1':type) (x2':(char)list) (ty2':type).
       (((x1:(char)list) = (x1':(char)list) /\
         (ty1:type) = (ty1':type)) /\
        (x2:(char)list) = (x2':(char)list) /\
        (ty2:type) = (ty2':type)) /\
       (ALPHAVARS:(term#term)list->term#term->bool)
       (env:(term#term)list)
       ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2':(char)list) (ty2':type))) =
  (ALPHAVARS:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
   (Var:(char)list->type->term) (x2:(char)list) (ty2:type)) [2]
    by MESON_TAC [];
  ((?(x1':(char)list) (ty1':type) (x2':(char)list) (ty2':type).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Var:(char)list->type->term) (x1':(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2':(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2':(char)list) (ty2':type))) \/
   (?(ty:type).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2:term).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2:term))) \/
   (?(x1':(char)list) (ty1':type) (t1:term) (x2':(char)list) (ty2':type) 
        (t2:term).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Abs:(char)list->type->term->term) (x1':(char)list) (ty1':type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2':(char)list) (ty2':type)
        (t2:term) /\
        (ty1':type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2':(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1:term),(t2:term)))) =
  (ALPHAVARS:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
   (Var:(char)list->type->term) (x2:(char)list) (ty2:type)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]),2;
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
   (Var:(char)list->type->term) (x2:(char)list) (ty2:type)) =
  (ALPHAVARS:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
   (Var:(char)list->type->term) (x2:(char)list) (ty2:type)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),3;
  ((?(x1':(char)list) (ty1':type) (x2:(char)list) (ty2':type).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Equal:type->term) (ty2:type) =
        (Var:(char)list->type->term) (x1':(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2:(char)list) (ty2':type))) \/
   (?(ty:type).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Equal:type->term) (ty2:type) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Equal:type->term) (ty2:type) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2:term).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Equal:type->term) (ty2:type) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2:term))) \/
   (?(x1':(char)list) (ty1':type) (t1:term) (x2:(char)list) (ty2':type) 
        (t2:term).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Equal:type->term) (ty2:type) =
        (Abs:(char)list->type->term->term) (x1':(char)list) (ty1':type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2':type)
        (t2:term) /\
        (ty1':type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2:(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1:term),(t2:term)))) =
  (F:bool) [5] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
   (Equal:type->term) (ty2:type)) =
  (F:bool) [6]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),5;
  ((?(x1':(char)list) (ty1':type) (x2:(char)list) (ty2':type).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Select:type->term) (ty2:type) =
        (Var:(char)list->type->term) (x1':(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2:(char)list) (ty2':type))) \/
   (?(ty:type).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Select:type->term) (ty2:type) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Select:type->term) (ty2:type) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2:term).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Select:type->term) (ty2:type) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2:term))) \/
   (?(x1':(char)list) (ty1':type) (t1:term) (x2:(char)list) (ty2':type) 
        (t2:term).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Select:type->term) (ty2:type) =
        (Abs:(char)list->type->term->term) (x1':(char)list) (ty1':type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2':type)
        (t2:term) /\
        (ty1':type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2:(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1:term),(t2:term)))) =
  (F:bool) [7] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
   (Select:type->term) (ty2:type)) =
  (F:bool) [8]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),7;
  ((?(x1':(char)list) (ty1':type) (x2:(char)list) (ty2:type).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Var:(char)list->type->term) (x1':(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2:(char)list) (ty2:type))) \/
   (?(ty:type).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2:term).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2:term))) \/
   (?(x1':(char)list) (ty1':type) (t1:term) (x2:(char)list) (ty2:type) 
        (t2:term).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Abs:(char)list->type->term->term) (x1':(char)list) (ty1':type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) /\
        (ty1':type) = (ty2:type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
        (env:(term#term)list))
        ((t1:term),(t2:term)))) =
  (F:bool) [9] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
   (Comb:term->term->term) (l2:term) (r2:term)) =
  (F:bool) [10]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),9;
  ((?(x1':(char)list) (ty1':type) (x2':(char)list) (ty2':type).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Var:(char)list->type->term) (x1':(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2':(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2':(char)list) (ty2':type))) \/
   (?(ty:type).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2':term).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2':term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2':term))) \/
   (?(x1':(char)list) (ty1':type) (t1:term) (x2':(char)list) (ty2':type) 
        (t2':term).
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Abs:(char)list->type->term->term) (x1':(char)list) (ty1':type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2':(char)list) (ty2':type)
        (t2':term) /\
        (ty1':type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2':(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1:term),(t2':term)))) =
  (F:bool) [11] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
   (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
   (t2:term)) =
  (F:bool) [12]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),11;
  ((?(x1:(char)list) (ty1':type) (x2':(char)list) (ty2':type).
        (Equal:type->term) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Var:(char)list->type->term) (x1:(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2':(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2':(char)list) (ty2':type))) \/
   (?(ty:type).
        (Equal:type->term) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Equal:type->term) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2:term).
        (Equal:type->term) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2:term))) \/
   (?(x1:(char)list) (ty1':type) (t1:term) (x2':(char)list) (ty2':type) 
        (t2:term).
        (Equal:type->term) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1':type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2':(char)list) (ty2':type)
        (t2:term) /\
        (ty1':type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2':(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1:term),(t2:term)))) =
  (F:bool) [13] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Equal:type->term) (ty1:type),
   (Var:(char)list->type->term) (x2:(char)list) (ty2:type)) =
  (F:bool) [14]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),13;
  (?(ty:type). (ty1:type) = (ty:type) /\ (ty2:type) = (ty:type)) =
  (ty1:type) =
  (ty2:type) [15] from MESON_TAC [];
  ((?(x1:(char)list) (ty1':type) (x2:(char)list) (ty2':type).
        (Equal:type->term) (ty1:type),(Equal:type->term) (ty2:type) =
        (Var:(char)list->type->term) (x1:(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2:(char)list) (ty2':type))) \/
   (?(ty:type).
        (Equal:type->term) (ty1:type),(Equal:type->term) (ty2:type) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Equal:type->term) (ty1:type),(Equal:type->term) (ty2:type) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2:term).
        (Equal:type->term) (ty1:type),(Equal:type->term) (ty2:type) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2:term))) \/
   (?(x1:(char)list) (ty1':type) (t1:term) (x2:(char)list) (ty2':type) 
        (t2:term).
        (Equal:type->term) (ty1:type),(Equal:type->term) (ty2:type) =
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1':type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2':type)
        (t2:term) /\
        (ty1':type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2:(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1:term),(t2:term)))) =
  (ty1:type) =
  (ty2:type) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]),15;
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Equal:type->term) (ty1:type),(Equal:type->term) (ty2:type)) =
  (ty1:type) =
  (ty2:type) [17]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),16;
  ((?(x1:(char)list) (ty1':type) (x2:(char)list) (ty2':type).
        (Equal:type->term) (ty1:type),(Select:type->term) (ty2:type) =
        (Var:(char)list->type->term) (x1:(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2:(char)list) (ty2':type))) \/
   (?(ty:type).
        (Equal:type->term) (ty1:type),(Select:type->term) (ty2:type) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Equal:type->term) (ty1:type),(Select:type->term) (ty2:type) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2:term).
        (Equal:type->term) (ty1:type),(Select:type->term) (ty2:type) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2:term))) \/
   (?(x1:(char)list) (ty1':type) (t1:term) (x2:(char)list) (ty2':type) 
        (t2:term).
        (Equal:type->term) (ty1:type),(Select:type->term) (ty2:type) =
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1':type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2':type)
        (t2:term) /\
        (ty1':type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2:(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1:term),(t2:term)))) =
  (F:bool) [18] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Equal:type->term) (ty1:type),(Select:type->term) (ty2:type)) =
  (F:bool) [19]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),18;
  ((?(x1:(char)list) (ty1':type) (x2:(char)list) (ty2:type).
        (Equal:type->term) (ty1:type),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Var:(char)list->type->term) (x1:(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2:(char)list) (ty2:type))) \/
   (?(ty:type).
        (Equal:type->term) (ty1:type),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Equal:type->term) (ty1:type),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2:term).
        (Equal:type->term) (ty1:type),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2:term))) \/
   (?(x1:(char)list) (ty1':type) (t1:term) (x2:(char)list) (ty2:type) (t2:term).
        (Equal:type->term) (ty1:type),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1':type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) /\
        (ty1':type) = (ty2:type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
        (env:(term#term)list))
        ((t1:term),(t2:term)))) =
  (F:bool) [20] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Equal:type->term) (ty1:type),
   (Comb:term->term->term) (l2:term) (r2:term)) =
  (F:bool) [21]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),20;
  ((?(x1:(char)list) (ty1':type) (x2':(char)list) (ty2':type).
        (Equal:type->term) (ty1:type),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Var:(char)list->type->term) (x1:(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2':(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2':(char)list) (ty2':type))) \/
   (?(ty:type).
        (Equal:type->term) (ty1:type),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Equal:type->term) (ty1:type),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2':term).
        (Equal:type->term) (ty1:type),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2':term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2':term))) \/
   (?(x1:(char)list) (ty1':type) (t1:term) (x2':(char)list) (ty2':type) 
        (t2':term).
        (Equal:type->term) (ty1:type),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1':type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2':(char)list) (ty2':type)
        (t2':term) /\
        (ty1':type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2':(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1:term),(t2':term)))) =
  (F:bool) [22] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Equal:type->term) (ty1:type),
   (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
   (t2:term)) =
  (F:bool) [23]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),22;
  ((?(x1:(char)list) (ty1':type) (x2':(char)list) (ty2':type).
        (Select:type->term) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Var:(char)list->type->term) (x1:(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2':(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2':(char)list) (ty2':type))) \/
   (?(ty:type).
        (Select:type->term) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Select:type->term) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2:term).
        (Select:type->term) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2:term))) \/
   (?(x1:(char)list) (ty1':type) (t1:term) (x2':(char)list) (ty2':type) 
        (t2:term).
        (Select:type->term) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1':type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2':(char)list) (ty2':type)
        (t2:term) /\
        (ty1':type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2':(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1:term),(t2:term)))) =
  (F:bool) [24] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Select:type->term) (ty1:type),
   (Var:(char)list->type->term) (x2:(char)list) (ty2:type)) =
  (F:bool) [25]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),24;
  ((?(x1:(char)list) (ty1':type) (x2:(char)list) (ty2':type).
        (Select:type->term) (ty1:type),(Equal:type->term) (ty2:type) =
        (Var:(char)list->type->term) (x1:(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2:(char)list) (ty2':type))) \/
   (?(ty:type).
        (Select:type->term) (ty1:type),(Equal:type->term) (ty2:type) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Select:type->term) (ty1:type),(Equal:type->term) (ty2:type) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2:term).
        (Select:type->term) (ty1:type),(Equal:type->term) (ty2:type) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2:term))) \/
   (?(x1:(char)list) (ty1':type) (t1:term) (x2:(char)list) (ty2':type) 
        (t2:term).
        (Select:type->term) (ty1:type),(Equal:type->term) (ty2:type) =
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1':type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2':type)
        (t2:term) /\
        (ty1':type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2:(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1:term),(t2:term)))) =
  (F:bool) [26] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Select:type->term) (ty1:type),(Equal:type->term) (ty2:type)) =
  (F:bool) [27]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),26;
  ((?(x1:(char)list) (ty1':type) (x2:(char)list) (ty2':type).
        (Select:type->term) (ty1:type),(Select:type->term) (ty2:type) =
        (Var:(char)list->type->term) (x1:(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2:(char)list) (ty2':type))) \/
   (?(ty:type).
        (Select:type->term) (ty1:type),(Select:type->term) (ty2:type) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Select:type->term) (ty1:type),(Select:type->term) (ty2:type) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2:term).
        (Select:type->term) (ty1:type),(Select:type->term) (ty2:type) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2:term))) \/
   (?(x1:(char)list) (ty1':type) (t1:term) (x2:(char)list) (ty2':type) 
        (t2:term).
        (Select:type->term) (ty1:type),(Select:type->term) (ty2:type) =
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1':type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2':type)
        (t2:term) /\
        (ty1':type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2:(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1:term),(t2:term)))) =
  (ty1:type) =
  (ty2:type) [28]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]),15;
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Select:type->term) (ty1:type),(Select:type->term) (ty2:type)) =
  (ty1:type) =
  (ty2:type) [29]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),28;
  ((?(x1:(char)list) (ty1':type) (x2:(char)list) (ty2:type).
        (Select:type->term) (ty1:type),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Var:(char)list->type->term) (x1:(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2:(char)list) (ty2:type))) \/
   (?(ty:type).
        (Select:type->term) (ty1:type),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Select:type->term) (ty1:type),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2:term).
        (Select:type->term) (ty1:type),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2:term))) \/
   (?(x1:(char)list) (ty1':type) (t1:term) (x2:(char)list) (ty2:type) (t2:term).
        (Select:type->term) (ty1:type),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1':type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) /\
        (ty1':type) = (ty2:type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
        (env:(term#term)list))
        ((t1:term),(t2:term)))) =
  (F:bool) [30] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Select:type->term) (ty1:type),
   (Comb:term->term->term) (l2:term) (r2:term)) =
  (F:bool) [31]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),30;
  ((?(x1:(char)list) (ty1':type) (x2':(char)list) (ty2':type).
        (Select:type->term) (ty1:type),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Var:(char)list->type->term) (x1:(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2':(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2':(char)list) (ty2':type))) \/
   (?(ty:type).
        (Select:type->term) (ty1:type),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Select:type->term) (ty1:type),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2':term).
        (Select:type->term) (ty1:type),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2':term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2':term))) \/
   (?(x1:(char)list) (ty1':type) (t1:term) (x2':(char)list) (ty2':type) 
        (t2':term).
        (Select:type->term) (ty1:type),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1':type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2':(char)list) (ty2':type)
        (t2':term) /\
        (ty1':type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1:(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2':(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1:term),(t2':term)))) =
  (F:bool) [32] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Select:type->term) (ty1:type),
   (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
   (t2:term)) =
  (F:bool) [33]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),32;
  ((?(x1:(char)list) (ty1:type) (x2':(char)list) (ty2':type).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Var:(char)list->type->term) (x2':(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
         (Var:(char)list->type->term) (x2':(char)list) (ty2':type))) \/
   (?(ty:type).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2:term).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2:term))) \/
   (?(x1:(char)list) (ty1:type) (t1:term) (x2':(char)list) (ty2':type) 
        (t2:term).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2':(char)list) (ty2':type)
        (t2:term) /\
        (ty1:type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
          (Var:(char)list->type->term) (x2':(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1:term),(t2:term)))) =
  (F:bool) [34] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Comb:term->term->term) (l1:term) (r1:term),
   (Var:(char)list->type->term) (x2:(char)list) (ty2:type)) =
  (F:bool) [35]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),34;
  ((?(x1:(char)list) (ty1:type) (x2:(char)list) (ty2':type).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Equal:type->term) (ty2:type) =
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
         (Var:(char)list->type->term) (x2:(char)list) (ty2':type))) \/
   (?(ty:type).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Equal:type->term) (ty2:type) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Equal:type->term) (ty2:type) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2:term).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Equal:type->term) (ty2:type) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2:term))) \/
   (?(x1:(char)list) (ty1:type) (t1:term) (x2:(char)list) (ty2':type) (t2:term).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Equal:type->term) (ty2:type) =
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2':type)
        (t2:term) /\
        (ty1:type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
          (Var:(char)list->type->term) (x2:(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1:term),(t2:term)))) =
  (F:bool) [36] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Comb:term->term->term) (l1:term) (r1:term),
   (Equal:type->term) (ty2:type)) =
  (F:bool) [37]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),36;
  ((?(x1:(char)list) (ty1:type) (x2:(char)list) (ty2':type).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Select:type->term) (ty2:type) =
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
         (Var:(char)list->type->term) (x2:(char)list) (ty2':type))) \/
   (?(ty:type).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Select:type->term) (ty2:type) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Select:type->term) (ty2:type) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2:term).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Select:type->term) (ty2:type) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2:term))) \/
   (?(x1:(char)list) (ty1:type) (t1:term) (x2:(char)list) (ty2':type) (t2:term).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Select:type->term) (ty2:type) =
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2':type)
        (t2:term) /\
        (ty1:type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
          (Var:(char)list->type->term) (x2:(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1:term),(t2:term)))) =
  (F:bool) [38] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Comb:term->term->term) (l1:term) (r1:term),
   (Select:type->term) (ty2:type)) =
  (F:bool) [39]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),38;
  (?(s1:term) (t1:term) (s2:term) (t2:term).
       (((l1:term) = (s1:term) /\ (r1:term) = (t1:term)) /\
        (l2:term) = (s2:term) /\
        (r2:term) = (t2:term)) /\
       (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
       ((s1:term),(s2:term)) /\
       (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
       ((t1:term),(t2:term))) =
  ((RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
   ((l1:term),(l2:term)) /\
   (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
   ((r1:term),(r2:term))) [40] from MESON_TAC [];
  ((?(x1:(char)list) (ty1:type) (x2:(char)list) (ty2:type).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
         (Var:(char)list->type->term) (x2:(char)list) (ty2:type))) \/
   (?(ty:type).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2:term).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2:term))) \/
   (?(x1:(char)list) (ty1:type) (t1:term) (x2:(char)list) (ty2:type) (t2:term).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) /\
        (ty1:type) = (ty2:type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
          (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
        (env:(term#term)list))
        ((t1:term),(t2:term)))) =
  ((RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
   ((l1:term),(l2:term)) /\
   (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
   ((r1:term),(r2:term))) [41]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]),40;
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Comb:term->term->term) (l1:term) (r1:term),
   (Comb:term->term->term) (l2:term) (r2:term)) =
  ((RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
   ((l1:term),(l2:term)) /\
   (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
   ((r1:term),(r2:term))) [42]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),41;
  ((?(x1:(char)list) (ty1:type) (x2':(char)list) (ty2':type).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Var:(char)list->type->term) (x2':(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
         (Var:(char)list->type->term) (x2':(char)list) (ty2':type))) \/
   (?(ty:type).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1:term) (s2:term) (t2':term).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Comb:term->term->term) (s1:term) (t1:term),
        (Comb:term->term->term) (s2:term) (t2':term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1:term),(t2':term))) \/
   (?(x1:(char)list) (ty1:type) (t1:term) (x2':(char)list) (ty2':type) 
        (t2':term).
        (Comb:term->term->term) (l1:term) (r1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2':(char)list) (ty2':type)
        (t2':term) /\
        (ty1:type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
          (Var:(char)list->type->term) (x2':(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1:term),(t2':term)))) =
  (F:bool) [43] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Comb:term->term->term) (l1:term) (r1:term),
   (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
   (t2:term)) =
  (F:bool) [44]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),43;
  ((?(x1':(char)list) (ty1':type) (x2':(char)list) (ty2':type).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Var:(char)list->type->term) (x1':(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2':(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2':(char)list) (ty2':type))) \/
   (?(ty:type).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1':term) (s2:term) (t2:term).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Comb:term->term->term) (s1:term) (t1':term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1':term),(t2:term))) \/
   (?(x1':(char)list) (ty1':type) (t1':term) (x2':(char)list) (ty2':type) 
        (t2:term).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (Abs:(char)list->type->term->term) (x1':(char)list) (ty1':type)
        (t1':term),
        (Abs:(char)list->type->term->term) (x2':(char)list) (ty2':type)
        (t2:term) /\
        (ty1':type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2':(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1':term),(t2:term)))) =
  (F:bool) [45] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
   (t1:term),
   (Var:(char)list->type->term) (x2:(char)list) (ty2:type)) =
  (F:bool) [46]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),45;
  ((?(x1':(char)list) (ty1':type) (x2:(char)list) (ty2':type).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Equal:type->term) (ty2:type) =
        (Var:(char)list->type->term) (x1':(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2:(char)list) (ty2':type))) \/
   (?(ty:type).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Equal:type->term) (ty2:type) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Equal:type->term) (ty2:type) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1':term) (s2:term) (t2:term).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Equal:type->term) (ty2:type) =
        (Comb:term->term->term) (s1:term) (t1':term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1':term),(t2:term))) \/
   (?(x1':(char)list) (ty1':type) (t1':term) (x2:(char)list) (ty2':type) 
        (t2:term).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Equal:type->term) (ty2:type) =
        (Abs:(char)list->type->term->term) (x1':(char)list) (ty1':type)
        (t1':term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2':type)
        (t2:term) /\
        (ty1':type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2:(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1':term),(t2:term)))) =
  (F:bool) [47] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
   (t1:term),
   (Equal:type->term) (ty2:type)) =
  (F:bool) [48]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),47;
  ((?(x1':(char)list) (ty1':type) (x2:(char)list) (ty2':type).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Select:type->term) (ty2:type) =
        (Var:(char)list->type->term) (x1':(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2:(char)list) (ty2':type))) \/
   (?(ty:type).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Select:type->term) (ty2:type) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Select:type->term) (ty2:type) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1':term) (s2:term) (t2:term).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Select:type->term) (ty2:type) =
        (Comb:term->term->term) (s1:term) (t1':term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1':term),(t2:term))) \/
   (?(x1':(char)list) (ty1':type) (t1':term) (x2:(char)list) (ty2':type) 
        (t2:term).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Select:type->term) (ty2:type) =
        (Abs:(char)list->type->term->term) (x1':(char)list) (ty1':type)
        (t1':term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2':type)
        (t2:term) /\
        (ty1':type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2:(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1':term),(t2:term)))) =
  (F:bool) [49] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
   (t1:term),
   (Select:type->term) (ty2:type)) =
  (F:bool) [50]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),49;
  ((?(x1':(char)list) (ty1':type) (x2:(char)list) (ty2:type).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Var:(char)list->type->term) (x1':(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2:(char)list) (ty2:type))) \/
   (?(ty:type).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1':term) (s2:term) (t2:term).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Comb:term->term->term) (s1:term) (t1':term),
        (Comb:term->term->term) (s2:term) (t2:term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1':term),(t2:term))) \/
   (?(x1':(char)list) (ty1':type) (t1':term) (x2:(char)list) (ty2:type) 
        (t2:term).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Comb:term->term->term) (l2:term) (r2:term) =
        (Abs:(char)list->type->term->term) (x1':(char)list) (ty1':type)
        (t1':term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) /\
        (ty1':type) = (ty2:type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
        (env:(term#term)list))
        ((t1':term),(t2:term)))) =
  (F:bool) [51] from REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ];
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
   (t1:term),
   (Comb:term->term->term) (l2:term) (r2:term)) =
  (F:bool) [52]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),51;
  (?(x1':(char)list) (ty1':type) (t1':term) (x2':(char)list) (ty2':type) 
       (t2':term).
       (((x1:(char)list) = (x1':(char)list) /\
         (ty1:type) = (ty1':type) /\
         (t1:term) = (t1':term)) /\
        (x2:(char)list) = (x2':(char)list) /\
        (ty2:type) = (ty2':type) /\
        (t2:term) = (t2':term)) /\
       (ty1':type) = (ty2':type) /\
       (RACONV:(term#term)list->term#term->bool)
       ((CONS:term#term->(term#term)list->(term#term)list)
        ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2':(char)list) (ty2':type))
       (env:(term#term)list))
       ((t1':term),(t2':term))) =
  ((ty1:type) = (ty2:type) /\
   (RACONV:(term#term)list->term#term->bool)
   ((CONS:term#term->(term#term)list->(term#term)list)
    ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
     (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
   (env:(term#term)list))
   ((t1:term),(t2:term))) [53] from MESON_TAC [];
  ((?(x1':(char)list) (ty1':type) (x2':(char)list) (ty2':type).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Var:(char)list->type->term) (x1':(char)list) (ty1':type),
        (Var:(char)list->type->term) (x2':(char)list) (ty2':type) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (env:(term#term)list)
        ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
         (Var:(char)list->type->term) (x2':(char)list) (ty2':type))) \/
   (?(ty:type).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Equal:type->term) (ty:type),(Equal:type->term) (ty:type)) \/
   (?(ty:type).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Select:type->term) (ty:type),(Select:type->term) (ty:type)) \/
   (?(s1:term) (t1':term) (s2:term) (t2':term).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Comb:term->term->term) (s1:term) (t1':term),
        (Comb:term->term->term) (s2:term) (t2':term) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((s1:term),(s2:term)) /\
        (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t1':term),(t2':term))) \/
   (?(x1':(char)list) (ty1':type) (t1':term) (x2':(char)list) (ty2':type) 
        (t2':term).
        (Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
        (t1:term),
        (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
        (t2:term) =
        (Abs:(char)list->type->term->term) (x1':(char)list) (ty1':type)
        (t1':term),
        (Abs:(char)list->type->term->term) (x2':(char)list) (ty2':type)
        (t2':term) /\
        (ty1':type) = (ty2':type) /\
        (RACONV:(term#term)list->term#term->bool)
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1':(char)list) (ty1':type),
          (Var:(char)list->type->term) (x2':(char)list) (ty2':type))
        (env:(term#term)list))
        ((t1':term),(t2':term)))) =
  ((ty1:type) = (ty2:type) /\
   (RACONV:(term#term)list->term#term->bool)
   ((CONS:term#term->(term#term)list->(term#term)list)
    ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
     (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
   (env:(term#term)list))
   ((t1:term),(t2:term))) [54]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_INJ; term_DISTINCT; PAIR_EQ]),53;
  (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
  ((Abs:(char)list->type->term->term) (x1:(char)list) (ty1:type)
   (t1:term),
   (Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
   (t2:term)) =
  ((ty1:type) = (ty2:type) /\
   (RACONV:(term#term)list->term#term->bool)
   ((CONS:term#term->(term#term)list->(term#term)list)
    ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
     (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
   (env:(term#term)list))
   ((t1:term),(t2:term))) [55]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [RACONV_CASES]),54;
qed
  by MIZ3_HOL_BRANCHES [] 25 (REPEAT CONJ_TAC),4,6,8,10,12,14,17,19,21,23,25,27,29,31,33,35,37,39,42,44,46,48,50,52,55;
|miz}));;

let ACONV = new_definition
 `ACONV t1 t2 <=> RACONV [] (t1,t2)`;;

(* ------------------------------------------------------------------------- *)
(* Reflexivity.                                                              *)
(* ------------------------------------------------------------------------- *)

let ALPHAVARS_REFL = Miz3_inline.prove
 (`!env t. ALL (\(s,t). s = t) env ==> ALPHAVARS env (t,t)`,
  ("@binding:Model/syntax.ml:176:4:ALPHAVARS_REFL:0", {miz|!(env:(?174384#?174384)list) (t:?174384).
    (ALL:(?174384#?174384->bool)->(?174384#?174384)list->bool)
    (\((s:?174384),(t:?174384)). (s:?174384) = (t:?174384))
    (env:(?174384#?174384)list)
    ==> (ALPHAVARS:(?174384#?174384)list->?174384#?174384->bool)
        (env:(?174384#?174384)list)
        ((t:?174384),(t:?174384)) [1]
proof
  !(p1:?174384) (p2:?174384) (a1:(?174384#?174384)list).
      (!(t:?174384).
           (ALL:(?174384#?174384->bool)->(?174384#?174384)list->bool)
           (\((s:?174384),(t:?174384)). (s:?174384) = (t:?174384))
           (a1:(?174384#?174384)list)
           ==> (ALPHAVARS:(?174384#?174384)list->?174384#?174384->bool)
               (a1:(?174384#?174384)list)
               ((t:?174384),(t:?174384)))
      ==> (!(t:?174384).
               (p1:?174384) = (p2:?174384) /\
               (ALL:(?174384#?174384->bool)->(?174384#?174384)list->bool)
               (\((s:?174384),(t:?174384)). (s:?174384) = (t:?174384))
               (a1:(?174384#?174384)list)
               ==> (t:?174384),(t:?174384) = (p1:?174384),(p2:?174384) \/
                   ~((p1:?174384) = (t:?174384)) /\
                   ~((p2:?174384) = (t:?174384)) /\
                   (ALPHAVARS:(?174384#?174384)list->?174384#?174384->bool)
                   (a1:(?174384#?174384)list)
                   ((t:?174384),(t:?174384))) [2] by MESON_TAC [PAIR_EQ];
  !(a0:?174384#?174384) (a1:(?174384#?174384)list).
      (!(t:?174384).
           (ALL:(?174384#?174384->bool)->(?174384#?174384)list->bool)
           (\((s:?174384),(t:?174384)). (s:?174384) = (t:?174384))
           (a1:(?174384#?174384)list)
           ==> (ALPHAVARS:(?174384#?174384)list->?174384#?174384->bool)
               (a1:(?174384#?174384)list)
               ((t:?174384),(t:?174384)))
      ==> (!(t:?174384).
               (\((s:?174384),(t:?174384)). (s:?174384) = (t:?174384))
               (a0:?174384#?174384) /\
               (ALL:(?174384#?174384->bool)->(?174384#?174384)list->bool)
               (\((s:?174384),(t:?174384)). (s:?174384) = (t:?174384))
               (a1:(?174384#?174384)list)
               ==> (t:?174384),(t:?174384) = (a0:?174384#?174384) \/
                   ~((FST:?174384#?174384->?174384)
                     (a0:?174384#?174384) =
                     (t:?174384)) /\
                   ~((SND:?174384#?174384->?174384)
                     (a0:?174384#?174384) =
                     (t:?174384)) /\
                   (ALPHAVARS:(?174384#?174384)list->?174384#?174384->bool)
                   (a1:(?174384#?174384)list)
                   ((t:?174384),(t:?174384))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM]),2;
  (!(t:?174384).
       (ALL:(?174384#?174384->bool)->(?174384#?174384)list->bool)
       (\((s:?174384),(t:?174384)). (s:?174384) = (t:?174384))
       []
       ==> (ALPHAVARS:(?174384#?174384)list->?174384#?174384->bool) []
           ((t:?174384),(t:?174384))) /\
  (!(a0:?174384#?174384) (a1:(?174384#?174384)list).
       (!(t:?174384).
            (ALL:(?174384#?174384->bool)->(?174384#?174384)list->bool)
            (\((s:?174384),(t:?174384)). (s:?174384) = (t:?174384))
            (a1:(?174384#?174384)list)
            ==> (ALPHAVARS:(?174384#?174384)list->?174384#?174384->bool)
                (a1:(?174384#?174384)list)
                ((t:?174384),(t:?174384)))
       ==> (!(t:?174384).
                (ALL:(?174384#?174384->bool)->(?174384#?174384)list->bool)
                (\((s:?174384),(t:?174384)). (s:?174384) = (t:?174384))
                ((CONS:?174384#?174384->(?174384#?174384)list->(?174384#?174384)list)
                 (a0:?174384#?174384)
                (a1:(?174384#?174384)list))
                ==> (ALPHAVARS:(?174384#?174384)list->?174384#?174384->bool)
                    ((CONS:?174384#?174384->(?174384#?174384)list->(?174384#?174384)list)
                     (a0:?174384#?174384)
                    (a1:(?174384#?174384)list))
                    ((t:?174384),(t:?174384)))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ALL; ALPHAVARS]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC list_INDUCT),4;
|miz}));;

let RACONV_REFL = Miz3_inline.prove
 (`!t env. ALL (\(s,t). s = t) env ==> RACONV env (t,t)`,
  ("@binding:Model/syntax.ml:182:4:RACONV_REFL:0", {miz|!(t:term) (env:(term#term)list).
    (ALL:(term#term->bool)->(term#term)list->bool)
    (\((s:term),(t:term)). (s:term) = (t:term))
    (env:(term#term)list)
    ==> (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
        ((t:term),(t:term)) [1]
proof
  !(env:(term#term)list) (a0:(char)list) (a1:type).
      (ALL:(term#term->bool)->(term#term)list->bool)
      (\((s:term),(t:term)). (s:term) = (t:term))
      (env:(term#term)list)
      ==> (ALPHAVARS:(term#term)list->term#term->bool)
          (env:(term#term)list)
          ((Var:(char)list->type->term) (a0:(char)list) (a1:type),
           (Var:(char)list->type->term) (a0:(char)list) (a1:type)) [2]
  proof
    let env be (term#term)list;
    let a0 be (char)list;
    let a1 be type;
    assume (ALL:(term#term->bool)->(term#term)list->bool)
           (\((s:term),(t:term)). (s:term) = (t:term))
           (env:(term#term)list) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [ALPHAVARS_REFL]),3;
  !(a1:term) (a0:term) (env:(term#term)list).
      (ALL:(term#term->bool)->(term#term)list->bool)
      (\((s:term),(t:term)). (s:term) = (t:term))
      (env:(term#term)list)
      ==> (!(env:(term#term)list).
               (ALL:(term#term->bool)->(term#term)list->bool)
               (\((s:term),(t:term)). (s:term) = (t:term))
               (env:(term#term)list)
               ==> (RACONV:(term#term)list->term#term->bool)
                   (env:(term#term)list)
                   ((a1:term),(a1:term)))
      ==> (!(env:(term#term)list).
               (ALL:(term#term->bool)->(term#term)list->bool)
               (\((s:term),(t:term)). (s:term) = (t:term))
               (env:(term#term)list)
               ==> (RACONV:(term#term)list->term#term->bool)
                   (env:(term#term)list)
                   ((a0:term),(a0:term)))
      ==> (RACONV:(term#term)list->term#term->bool)
          (env:(term#term)list)
          ((a0:term),(a0:term)) [4]
  proof
    let a1 a0 be term;
    let env be (term#term)list;
    assume (ALL:(term#term->bool)->(term#term)list->bool)
           (\((s:term),(t:term)). (s:term) = (t:term))
           (env:(term#term)list) [5];
    assume !(env:(term#term)list).
               (ALL:(term#term->bool)->(term#term)list->bool)
               (\((s:term),(t:term)). (s:term) = (t:term))
               (env:(term#term)list)
               ==> (RACONV:(term#term)list->term#term->bool)
                   (env:(term#term)list)
                   ((a1:term),(a1:term)) [6];
    assume !(env:(term#term)list).
               (ALL:(term#term->bool)->(term#term)list->bool)
               (\((s:term),(t:term)). (s:term) = (t:term))
               (env:(term#term)list)
               ==> (RACONV:(term#term)list->term#term->bool)
                   (env:(term#term)list)
                   ((a0:term),(a0:term)) [7];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),7,6,5;
  !(a0:term) (a1:term) (env:(term#term)list).
      (ALL:(term#term->bool)->(term#term)list->bool)
      (\((s:term),(t:term)). (s:term) = (t:term))
      (env:(term#term)list)
      ==> (!(env:(term#term)list).
               (ALL:(term#term->bool)->(term#term)list->bool)
               (\((s:term),(t:term)). (s:term) = (t:term))
               (env:(term#term)list)
               ==> (RACONV:(term#term)list->term#term->bool)
                   (env:(term#term)list)
                   ((a1:term),(a1:term)))
      ==> (!(env:(term#term)list).
               (ALL:(term#term->bool)->(term#term)list->bool)
               (\((s:term),(t:term)). (s:term) = (t:term))
               (env:(term#term)list)
               ==> (RACONV:(term#term)list->term#term->bool)
                   (env:(term#term)list)
                   ((a0:term),(a0:term)))
      ==> (RACONV:(term#term)list->term#term->bool)
          (env:(term#term)list)
          ((a1:term),(a1:term)) [8]
  proof
    let a0 a1 be term;
    let env be (term#term)list;
    assume (ALL:(term#term->bool)->(term#term)list->bool)
           (\((s:term),(t:term)). (s:term) = (t:term))
           (env:(term#term)list) [9];
    assume !(env:(term#term)list).
               (ALL:(term#term->bool)->(term#term)list->bool)
               (\((s:term),(t:term)). (s:term) = (t:term))
               (env:(term#term)list)
               ==> (RACONV:(term#term)list->term#term->bool)
                   (env:(term#term)list)
                   ((a1:term),(a1:term)) [10];
    assume !(env:(term#term)list).
               (ALL:(term#term->bool)->(term#term)list->bool)
               (\((s:term),(t:term)). (s:term) = (t:term))
               (env:(term#term)list)
               ==> (RACONV:(term#term)list->term#term->bool)
                   (env:(term#term)list)
                   ((a0:term),(a0:term)) [11];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),11,10,9;
  !(a0:(char)list) (a1:type) (env:(term#term)list) (a2:term).
      (ALL:(term#term->bool)->(term#term)list->bool)
      (\((s:term),(t:term)). (s:term) = (t:term))
      (env:(term#term)list)
      ==> (!(env:(term#term)list).
               (ALL:(term#term->bool)->(term#term)list->bool)
               (\((s:term),(t:term)). (s:term) = (t:term))
               (env:(term#term)list)
               ==> (RACONV:(term#term)list->term#term->bool)
                   (env:(term#term)list)
                   ((a2:term),(a2:term)))
      ==> (RACONV:(term#term)list->term#term->bool)
          ((CONS:term#term->(term#term)list->(term#term)list)
           ((Var:(char)list->type->term) (a0:(char)list) (a1:type),
            (Var:(char)list->type->term) (a0:(char)list) (a1:type))
          (env:(term#term)list))
          ((a2:term),(a2:term)) [12]
  proof
    let a0 be (char)list;
    let a1 be type;
    let env be (term#term)list;
    let a2 be term;
    assume (ALL:(term#term->bool)->(term#term)list->bool)
           (\((s:term),(t:term)). (s:term) = (t:term))
           (env:(term#term)list) [13];
    assume !(env:(term#term)list).
               (ALL:(term#term->bool)->(term#term)list->bool)
               (\((s:term),(t:term)). (s:term) = (t:term))
               (env:(term#term)list)
               ==> (RACONV:(term#term)list->term#term->bool)
                   (env:(term#term)list)
                   ((a2:term),(a2:term)) [14];
    (ALL:(term#term->bool)->(term#term)list->bool)
    (\((s:term),(t:term)). (s:term) = (t:term))
    ((CONS:term#term->(term#term)list->(term#term)list)
     ((Var:(char)list->type->term) (a0:(char)list) (a1:type),
      (Var:(char)list->type->term) (a0:(char)list) (a1:type))
    (env:(term#term)list)) [15]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL]),13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),14,13,15;
  (!(a0:(char)list) (a1:type) (env:(term#term)list).
       (ALL:(term#term->bool)->(term#term)list->bool)
       (\((s:term),(t:term)). (s:term) = (t:term))
       (env:(term#term)list)
       ==> (ALPHAVARS:(term#term)list->term#term->bool)
           (env:(term#term)list)
           ((Var:(char)list->type->term) (a0:(char)list) (a1:type),
            (Var:(char)list->type->term) (a0:(char)list) (a1:type))) /\
  (!(a0:term) (a1:term).
       (!(env:(term#term)list).
            (ALL:(term#term->bool)->(term#term)list->bool)
            (\((s:term),(t:term)). (s:term) = (t:term))
            (env:(term#term)list)
            ==> (RACONV:(term#term)list->term#term->bool)
                (env:(term#term)list)
                ((a0:term),(a0:term))) /\
       (!(env:(term#term)list).
            (ALL:(term#term->bool)->(term#term)list->bool)
            (\((s:term),(t:term)). (s:term) = (t:term))
            (env:(term#term)list)
            ==> (RACONV:(term#term)list->term#term->bool)
                (env:(term#term)list)
                ((a1:term),(a1:term)))
       ==> (!(env:(term#term)list).
                (ALL:(term#term->bool)->(term#term)list->bool)
                (\((s:term),(t:term)). (s:term) = (t:term))
                (env:(term#term)list)
                ==> (RACONV:(term#term)list->term#term->bool)
                    (env:(term#term)list)
                    ((a0:term),(a0:term)) /\
                    (RACONV:(term#term)list->term#term->bool)
                    (env:(term#term)list)
                    ((a1:term),(a1:term)))) /\
  (!(a0:(char)list) (a1:type) (a2:term).
       (!(env:(term#term)list).
            (ALL:(term#term->bool)->(term#term)list->bool)
            (\((s:term),(t:term)). (s:term) = (t:term))
            (env:(term#term)list)
            ==> (RACONV:(term#term)list->term#term->bool)
                (env:(term#term)list)
                ((a2:term),(a2:term)))
       ==> (!(env:(term#term)list).
                (ALL:(term#term->bool)->(term#term)list->bool)
                (\((s:term),(t:term)). (s:term) = (t:term))
                (env:(term#term)list)
                ==> (RACONV:(term#term)list->term#term->bool)
                    ((CONS:term#term->(term#term)list->(term#term)list)
                     ((Var:(char)list->type->term) (a0:(char)list)
                      (a1:type),
                      (Var:(char)list->type->term) (a0:(char)list)
                      (a1:type))
                    (env:(term#term)list))
                    ((a2:term),(a2:term)))) [16]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),2,4,8,12;
  (!(a0:(char)list) (a1:type) (env:(term#term)list).
       (ALL:(term#term->bool)->(term#term)list->bool)
       (\((s:term),(t:term)). (s:term) = (t:term))
       (env:(term#term)list)
       ==> (RACONV:(term#term)list->term#term->bool)
           (env:(term#term)list)
           ((Var:(char)list->type->term) (a0:(char)list) (a1:type),
            (Var:(char)list->type->term) (a0:(char)list) (a1:type))) /\
  (!(a:type) (env:(term#term)list).
       (ALL:(term#term->bool)->(term#term)list->bool)
       (\((s:term),(t:term)). (s:term) = (t:term))
       (env:(term#term)list)
       ==> (RACONV:(term#term)list->term#term->bool)
           (env:(term#term)list)
           ((Equal:type->term) (a:type),(Equal:type->term) (a:type))) /\
  (!(a:type) (env:(term#term)list).
       (ALL:(term#term->bool)->(term#term)list->bool)
       (\((s:term),(t:term)). (s:term) = (t:term))
       (env:(term#term)list)
       ==> (RACONV:(term#term)list->term#term->bool)
           (env:(term#term)list)
           ((Select:type->term) (a:type),(Select:type->term) (a:type))) /\
  (!(a0:term) (a1:term).
       (!(env:(term#term)list).
            (ALL:(term#term->bool)->(term#term)list->bool)
            (\((s:term),(t:term)). (s:term) = (t:term))
            (env:(term#term)list)
            ==> (RACONV:(term#term)list->term#term->bool)
                (env:(term#term)list)
                ((a0:term),(a0:term))) /\
       (!(env:(term#term)list).
            (ALL:(term#term->bool)->(term#term)list->bool)
            (\((s:term),(t:term)). (s:term) = (t:term))
            (env:(term#term)list)
            ==> (RACONV:(term#term)list->term#term->bool)
                (env:(term#term)list)
                ((a1:term),(a1:term)))
       ==> (!(env:(term#term)list).
                (ALL:(term#term->bool)->(term#term)list->bool)
                (\((s:term),(t:term)). (s:term) = (t:term))
                (env:(term#term)list)
                ==> (RACONV:(term#term)list->term#term->bool)
                    (env:(term#term)list)
                    ((Comb:term->term->term) (a0:term) (a1:term),
                     (Comb:term->term->term) (a0:term) (a1:term)))) /\
  (!(a0:(char)list) (a1:type) (a2:term).
       (!(env:(term#term)list).
            (ALL:(term#term->bool)->(term#term)list->bool)
            (\((s:term),(t:term)). (s:term) = (t:term))
            (env:(term#term)list)
            ==> (RACONV:(term#term)list->term#term->bool)
                (env:(term#term)list)
                ((a2:term),(a2:term)))
       ==> (!(env:(term#term)list).
                (ALL:(term#term->bool)->(term#term)list->bool)
                (\((s:term),(t:term)). (s:term) = (t:term))
                (env:(term#term)list)
                ==> (RACONV:(term#term)list->term#term->bool)
                    (env:(term#term)list)
                    ((Abs:(char)list->type->term->term) (a0:(char)list)
                     (a1:type)
                     (a2:term),
                     (Abs:(char)list->type->term->term) (a0:(char)list)
                     (a1:type)
                     (a2:term)))) [17]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RACONV]),16;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),17;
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
  ("@binding:Model/syntax.ml:200:4:ALPHAVARS_TYPE:0", {miz|!(env:(term#term)list) (s:term) (t:term).
    (ALPHAVARS:(term#term)list->term#term->bool) (env:(term#term)list)
    ((s:term),(t:term)) /\
    (ALL:(term#term->bool)->(term#term)list->bool)
    (\((x:term),(y:term)).
         (welltyped:term->bool) (x:term) /\
         (welltyped:term->bool) (y:term) /\
         (typeof:term->type) (x:term) = (typeof:term->type) (y:term))
    (env:(term#term)list) /\
    (welltyped:term->bool) (s:term) /\
    (welltyped:term->bool) (t:term)
    ==> (typeof:term->type) (s:term) = (typeof:term->type) (t:term) [1]
proof
  !(s:term) (t:term).
      (s:term) = (t:term) /\
      (welltyped:term->bool) (s:term) /\
      (welltyped:term->bool) (t:term)
      ==> (typeof:term->type) (s:term) = (typeof:term->type) (t:term) [2]
    by SIMP_TAC [];
  !(p2:term) (p1:term) (s:term) (t:term) (a1:(term#term)list).
      (welltyped:term->bool) (t:term)
      ==> (welltyped:term->bool) (s:term)
      ==> (ALL:(term#term->bool)->(term#term)list->bool)
          (\((x:term),(y:term)).
               (welltyped:term->bool) (x:term) /\
               (welltyped:term->bool) (y:term) /\
               (typeof:term->type) (x:term) =
               (typeof:term->type) (y:term))
          (a1:(term#term)list)
      ==> (typeof:term->type) (p1:term) = (typeof:term->type) (p2:term)
      ==> (welltyped:term->bool) (p2:term)
      ==> (welltyped:term->bool) (p1:term)
      ==> (t:term) = (p2:term)
      ==> (s:term) = (p1:term)
      ==> (!(s:term) (t:term).
               (ALPHAVARS:(term#term)list->term#term->bool)
               (a1:(term#term)list)
               ((s:term),(t:term)) /\
               (ALL:(term#term->bool)->(term#term)list->bool)
               (\((x:term),(y:term)).
                    (welltyped:term->bool) (x:term) /\
                    (welltyped:term->bool) (y:term) /\
                    (typeof:term->type) (x:term) =
                    (typeof:term->type) (y:term))
               (a1:(term#term)list) /\
               (welltyped:term->bool) (s:term) /\
               (welltyped:term->bool) (t:term)
               ==> (typeof:term->type) (s:term) =
                   (typeof:term->type) (t:term))
      ==> (typeof:term->type) (s:term) = (typeof:term->type) (t:term) [3]
  proof
    let p2 p1 s t be term;
    let a1 be (term#term)list;
    assume (welltyped:term->bool) (t:term) [4];
    assume (welltyped:term->bool) (s:term) [5];
    assume (ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           (a1:(term#term)list) [6];
    assume (typeof:term->type) (p1:term) =
           (typeof:term->type) (p2:term) [7];
    assume (welltyped:term->bool) (p2:term) [8];
    assume (welltyped:term->bool) (p1:term) [9];
    assume (t:term) = (p2:term) [10];
    assume (s:term) = (p1:term) [11];
    assume !(s:term) (t:term).
               (ALPHAVARS:(term#term)list->term#term->bool)
               (a1:(term#term)list)
               ((s:term),(t:term)) /\
               (ALL:(term#term->bool)->(term#term)list->bool)
               (\((x:term),(y:term)).
                    (welltyped:term->bool) (x:term) /\
                    (welltyped:term->bool) (y:term) /\
                    (typeof:term->type) (x:term) =
                    (typeof:term->type) (y:term))
               (a1:(term#term)list) /\
               (welltyped:term->bool) (s:term) /\
               (welltyped:term->bool) (t:term)
               ==> (typeof:term->type) (s:term) =
                   (typeof:term->type) (t:term) [12];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),12,11,10,9,8,7,6,5,4;
  !(p2:term) (p1:term) (s:term) (t:term) (a1:(term#term)list).
      (welltyped:term->bool) (t:term)
      ==> (welltyped:term->bool) (s:term)
      ==> (ALL:(term#term->bool)->(term#term)list->bool)
          (\((x:term),(y:term)).
               (welltyped:term->bool) (x:term) /\
               (welltyped:term->bool) (y:term) /\
               (typeof:term->type) (x:term) =
               (typeof:term->type) (y:term))
          (a1:(term#term)list)
      ==> (typeof:term->type) (p1:term) = (typeof:term->type) (p2:term)
      ==> (welltyped:term->bool) (p2:term)
      ==> (welltyped:term->bool) (p1:term)
      ==> (ALPHAVARS:(term#term)list->term#term->bool)
          (a1:(term#term)list)
          ((s:term),(t:term))
      ==> ~((p2:term) = (t:term))
      ==> ~((p1:term) = (s:term))
      ==> (!(s:term) (t:term).
               (ALPHAVARS:(term#term)list->term#term->bool)
               (a1:(term#term)list)
               ((s:term),(t:term)) /\
               (ALL:(term#term->bool)->(term#term)list->bool)
               (\((x:term),(y:term)).
                    (welltyped:term->bool) (x:term) /\
                    (welltyped:term->bool) (y:term) /\
                    (typeof:term->type) (x:term) =
                    (typeof:term->type) (y:term))
               (a1:(term#term)list) /\
               (welltyped:term->bool) (s:term) /\
               (welltyped:term->bool) (t:term)
               ==> (typeof:term->type) (s:term) =
                   (typeof:term->type) (t:term))
      ==> (typeof:term->type) (s:term) = (typeof:term->type) (t:term) [13]
  proof
    let p2 p1 s t be term;
    let a1 be (term#term)list;
    assume (welltyped:term->bool) (t:term) [14];
    assume (welltyped:term->bool) (s:term) [15];
    assume (ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           (a1:(term#term)list) [16];
    assume (typeof:term->type) (p1:term) =
           (typeof:term->type) (p2:term) [17];
    assume (welltyped:term->bool) (p2:term) [18];
    assume (welltyped:term->bool) (p1:term) [19];
    assume (ALPHAVARS:(term#term)list->term#term->bool)
           (a1:(term#term)list)
           ((s:term),(t:term)) [20];
    assume ~((p2:term) = (t:term)) [21];
    assume ~((p1:term) = (s:term)) [22];
    assume !(s:term) (t:term).
               (ALPHAVARS:(term#term)list->term#term->bool)
               (a1:(term#term)list)
               ((s:term),(t:term)) /\
               (ALL:(term#term->bool)->(term#term)list->bool)
               (\((x:term),(y:term)).
                    (welltyped:term->bool) (x:term) /\
                    (welltyped:term->bool) (y:term) /\
                    (typeof:term->type) (x:term) =
                    (typeof:term->type) (y:term))
               (a1:(term#term)list) /\
               (welltyped:term->bool) (s:term) /\
               (welltyped:term->bool) (t:term)
               ==> (typeof:term->type) (s:term) =
                   (typeof:term->type) (t:term) [23];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),23,22,21,20,19,18,17,16,15,14;
  !(p1:term) (p2:term) (a1:(term#term)list).
      (!(s:term) (t:term).
           (ALPHAVARS:(term#term)list->term#term->bool)
           (a1:(term#term)list)
           ((s:term),(t:term)) /\
           (ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           (a1:(term#term)list) /\
           (welltyped:term->bool) (s:term) /\
           (welltyped:term->bool) (t:term)
           ==> (typeof:term->type) (s:term) =
               (typeof:term->type) (t:term))
      ==> (!(s:term) (t:term).
               ((s:term) = (p1:term) /\ (t:term) = (p2:term) \/
                ~((p1:term) = (s:term)) /\
                ~((p2:term) = (t:term)) /\
                (ALPHAVARS:(term#term)list->term#term->bool)
                (a1:(term#term)list)
                ((s:term),(t:term))) /\
               (((welltyped:term->bool) (p1:term) /\
                 (welltyped:term->bool) (p2:term) /\
                 (typeof:term->type) (p1:term) =
                 (typeof:term->type) (p2:term)) /\
                (ALL:(term#term->bool)->(term#term)list->bool)
                (\((x:term),(y:term)).
                     (welltyped:term->bool) (x:term) /\
                     (welltyped:term->bool) (y:term) /\
                     (typeof:term->type) (x:term) =
                     (typeof:term->type) (y:term))
                (a1:(term#term)list)) /\
               (welltyped:term->bool) (s:term) /\
               (welltyped:term->bool) (t:term)
               ==> (typeof:term->type) (s:term) =
                   (typeof:term->type) (t:term)) [24]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),3,13;
  (!(s:term) (t:term).
       (s:term) = (t:term) /\
       (welltyped:term->bool) (s:term) /\
       (welltyped:term->bool) (t:term)
       ==> (typeof:term->type) (s:term) = (typeof:term->type) (t:term)) /\
  (!(p1:term) (p2:term) (a1:(term#term)list).
       (!(s:term) (t:term).
            (ALPHAVARS:(term#term)list->term#term->bool)
            (a1:(term#term)list)
            ((s:term),(t:term)) /\
            (ALL:(term#term->bool)->(term#term)list->bool)
            (\((x:term),(y:term)).
                 (welltyped:term->bool) (x:term) /\
                 (welltyped:term->bool) (y:term) /\
                 (typeof:term->type) (x:term) =
                 (typeof:term->type) (y:term))
            (a1:(term#term)list) /\
            (welltyped:term->bool) (s:term) /\
            (welltyped:term->bool) (t:term)
            ==> (typeof:term->type) (s:term) =
                (typeof:term->type) (t:term))
       ==> (!(s:term) (t:term).
                ((s:term) = (p1:term) /\ (t:term) = (p2:term) \/
                 ~((p1:term) = (s:term)) /\
                 ~((p2:term) = (t:term)) /\
                 (ALPHAVARS:(term#term)list->term#term->bool)
                 (a1:(term#term)list)
                 ((s:term),(t:term))) /\
                (((welltyped:term->bool) (p1:term) /\
                  (welltyped:term->bool) (p2:term) /\
                  (typeof:term->type) (p1:term) =
                  (typeof:term->type) (p2:term)) /\
                 (ALL:(term#term->bool)->(term#term)list->bool)
                 (\((x:term),(y:term)).
                      (welltyped:term->bool) (x:term) /\
                      (welltyped:term->bool) (y:term) /\
                      (typeof:term->type) (x:term) =
                      (typeof:term->type) (y:term))
                 (a1:(term#term)list)) /\
                (welltyped:term->bool) (s:term) /\
                (welltyped:term->bool) (t:term)
                ==> (typeof:term->type) (s:term) =
                    (typeof:term->type) (t:term))) [25]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,24;
  (!(s:term) (t:term).
       (ALPHAVARS:(term#term)list->term#term->bool) []
       ((s:term),(t:term)) /\
       (ALL:(term#term->bool)->(term#term)list->bool)
       (\((x:term),(y:term)).
            (welltyped:term->bool) (x:term) /\
            (welltyped:term->bool) (y:term) /\
            (typeof:term->type) (x:term) = (typeof:term->type) (y:term))
       [] /\
       (welltyped:term->bool) (s:term) /\
       (welltyped:term->bool) (t:term)
       ==> (typeof:term->type) (s:term) = (typeof:term->type) (t:term)) /\
  (!(a0:term#term) (a1:(term#term)list).
       (!(s:term) (t:term).
            (ALPHAVARS:(term#term)list->term#term->bool)
            (a1:(term#term)list)
            ((s:term),(t:term)) /\
            (ALL:(term#term->bool)->(term#term)list->bool)
            (\((x:term),(y:term)).
                 (welltyped:term->bool) (x:term) /\
                 (welltyped:term->bool) (y:term) /\
                 (typeof:term->type) (x:term) =
                 (typeof:term->type) (y:term))
            (a1:(term#term)list) /\
            (welltyped:term->bool) (s:term) /\
            (welltyped:term->bool) (t:term)
            ==> (typeof:term->type) (s:term) =
                (typeof:term->type) (t:term))
       ==> (!(s:term) (t:term).
                (ALPHAVARS:(term#term)list->term#term->bool)
                ((CONS:term#term->(term#term)list->(term#term)list)
                 (a0:term#term)
                (a1:(term#term)list))
                ((s:term),(t:term)) /\
                (ALL:(term#term->bool)->(term#term)list->bool)
                (\((x:term),(y:term)).
                     (welltyped:term->bool) (x:term) /\
                     (welltyped:term->bool) (y:term) /\
                     (typeof:term->type) (x:term) =
                     (typeof:term->type) (y:term))
                ((CONS:term#term->(term#term)list->(term#term)list)
                 (a0:term#term)
                (a1:(term#term)list)) /\
                (welltyped:term->bool) (s:term) /\
                (welltyped:term->bool) (t:term)
                ==> (typeof:term->type) (s:term) =
                    (typeof:term->type) (t:term))) [26]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM; ALPHAVARS; ALL; PAIR_EQ]),25;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC list_INDUCT),26;
|miz}));;

let RACONV_TYPE = Miz3_inline.prove
 (`!env p. RACONV env p
           ==> ALL (\(x,y). welltyped x /\ welltyped y /\
                        (typeof x = typeof y)) env /\
               welltyped (FST p) /\ welltyped (SND p)
               ==> (typeof (FST p) = typeof (SND p))`,
  ("@binding:Model/syntax.ml:212:4:RACONV_TYPE:0", {miz|!(env:(term#term)list) (p:term#term).
    (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
    (p:term#term)
    ==> (ALL:(term#term->bool)->(term#term)list->bool)
        (\((x:term),(y:term)).
             (welltyped:term->bool) (x:term) /\
             (welltyped:term->bool) (y:term) /\
             (typeof:term->type) (x:term) =
             (typeof:term->type) (y:term))
        (env:(term#term)list) /\
        (welltyped:term->bool) ((FST:term#term->term) (p:term#term)) /\
        (welltyped:term->bool) ((SND:term#term->term) (p:term#term))
    ==> (typeof:term->type) ((FST:term#term->term) (p:term#term)) =
        (typeof:term->type) ((SND:term#term->term) (p:term#term)) [1]
proof
  !(env:(term#term)list) (x1:(char)list) (x2:(char)list) 
      (ty1:type) (ty2:type).
      (welltyped:term->bool)
      ((Var:(char)list->type->term) (x2:(char)list) (ty2:type))
      ==> (welltyped:term->bool)
          ((Var:(char)list->type->term) (x1:(char)list) (ty1:type))
      ==> (ALL:(term#term->bool)->(term#term)list->bool)
          (\((x:term),(y:term)).
               (welltyped:term->bool) (x:term) /\
               (welltyped:term->bool) (y:term) /\
               (typeof:term->type) (x:term) =
               (typeof:term->type) (y:term))
          (env:(term#term)list)
      ==> (ALPHAVARS:(term#term)list->term#term->bool)
          (env:(term#term)list)
          ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
           (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
      ==> (ty1:type) = (ty2:type) [2]
  proof
    let env be (term#term)list;
    let x1 x2 be (char)list;
    let ty1 ty2 be type;
    assume (welltyped:term->bool)
           ((Var:(char)list->type->term) (x2:(char)list) (ty2:type)) [3];
    assume (welltyped:term->bool)
           ((Var:(char)list->type->term) (x1:(char)list) (ty1:type)) [4];
    assume (ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           (env:(term#term)list) [5];
    assume (ALPHAVARS:(term#term)list->term#term->bool)
           (env:(term#term)list)
           ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
            (Var:(char)list->type->term) (x2:(char)list) (ty2:type)) [6];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [typeof; ALPHAVARS_TYPE]),6,5,4,3;
  !(t1:term) (t2:term) (s1:term) (s2:term) (env:(term#term)list).
      (welltyped:term->bool)
      ((Comb:term->term->term) (s2:term) (t2:term))
      ==> (welltyped:term->bool)
          ((Comb:term->term->term) (s1:term) (t1:term))
      ==> (ALL:(term#term->bool)->(term#term)list->bool)
          (\((x:term),(y:term)).
               (welltyped:term->bool) (x:term) /\
               (welltyped:term->bool) (y:term) /\
               (typeof:term->type) (x:term) =
               (typeof:term->type) (y:term))
          (env:(term#term)list)
      ==> ((ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           (env:(term#term)list) /\
           (welltyped:term->bool) (t1:term) /\
           (welltyped:term->bool) (t2:term)
           ==> (typeof:term->type) (t1:term) =
               (typeof:term->type) (t2:term))
      ==> ((ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           (env:(term#term)list) /\
           (welltyped:term->bool) (s1:term) /\
           (welltyped:term->bool) (s2:term)
           ==> (typeof:term->type) (s1:term) =
               (typeof:term->type) (s2:term))
      ==> (codomain:type->type) ((typeof:term->type) (s1:term)) =
          (codomain:type->type) ((typeof:term->type) (s2:term)) [7]
  proof
    let t1 t2 s1 s2 be term;
    let env be (term#term)list;
    assume (welltyped:term->bool)
           ((Comb:term->term->term) (s2:term) (t2:term)) [8];
    assume (welltyped:term->bool)
           ((Comb:term->term->term) (s1:term) (t1:term)) [9];
    assume (ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           (env:(term#term)list) [10];
    assume (ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           (env:(term#term)list) /\
           (welltyped:term->bool) (t1:term) /\
           (welltyped:term->bool) (t2:term)
           ==> (typeof:term->type) (t1:term) =
               (typeof:term->type) (t2:term) [11];
    assume (ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           (env:(term#term)list) /\
           (welltyped:term->bool) (s1:term) /\
           (welltyped:term->bool) (s2:term)
           ==> (typeof:term->type) (s1:term) =
               (typeof:term->type) (s2:term) [12];
    (welltyped:term->bool) (s1:term) /\
    (welltyped:term->bool) (s2:term) [13]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [WELLTYPED_CLAUSES]),11,10,9,8;
    (ALL:(term#term->bool)->(term#term)list->bool)
    (\((x:term),(y:term)).
         (welltyped:term->bool) (x:term) /\
         (welltyped:term->bool) (y:term) /\
         (typeof:term->type) (x:term) = (typeof:term->type) (y:term))
    (env:(term#term)list) /\
    (welltyped:term->bool) (s1:term) /\
    (welltyped:term->bool) (s2:term) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,9,8,13;
    (typeof:term->type) (s1:term) = (typeof:term->type) (s2:term) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),12,11,10,9,8,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),12,11,10,9,8,15;
  !(x1:(char)list) (x2:(char)list) (env:(term#term)list) 
      (ty1:type) (ty2:type) (t1:term) (t2:term).
      (welltyped:term->bool)
      ((Abs:(char)list->type->term->term) (x2:(char)list) (ty2:type)
      (t2:term))
      ==> (welltyped:term->bool)
          ((Abs:(char)list->type->term->term) (x1:(char)list)
           (ty1:type)
          (t1:term))
      ==> (ALL:(term#term->bool)->(term#term)list->bool)
          (\((x:term),(y:term)).
               (welltyped:term->bool) (x:term) /\
               (welltyped:term->bool) (y:term) /\
               (typeof:term->type) (x:term) =
               (typeof:term->type) (y:term))
          (env:(term#term)list)
      ==> ((ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           ((CONS:term#term->(term#term)list->(term#term)list)
            ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
             (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
           (env:(term#term)list)) /\
           (welltyped:term->bool) (t1:term) /\
           (welltyped:term->bool) (t2:term)
           ==> (typeof:term->type) (t1:term) =
               (typeof:term->type) (t2:term))
      ==> (ty1:type) = (ty2:type)
      ==> (Fun:type->type->type) (ty1:type)
          ((typeof:term->type) (t1:term)) =
          (Fun:type->type->type) (ty2:type)
          ((typeof:term->type) (t2:term)) [16]
  proof
    let x1 x2 be (char)list;
    let env be (term#term)list;
    let ty1 ty2 be type;
    let t1 t2 be term;
    assume (welltyped:term->bool)
           ((Abs:(char)list->type->term->term) (x2:(char)list)
            (ty2:type)
           (t2:term)) [17];
    assume (welltyped:term->bool)
           ((Abs:(char)list->type->term->term) (x1:(char)list)
            (ty1:type)
           (t1:term)) [18];
    assume (ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           (env:(term#term)list) [19];
    assume (ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           ((CONS:term#term->(term#term)list->(term#term)list)
            ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
             (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
           (env:(term#term)list)) /\
           (welltyped:term->bool) (t1:term) /\
           (welltyped:term->bool) (t2:term)
           ==> (typeof:term->type) (t1:term) =
               (typeof:term->type) (t2:term) [20];
    assume (ty1:type) = (ty2:type) [21];
    ((welltyped:term->bool)
     ((Var:(char)list->type->term) (x1:(char)list) (ty2:type)) /\
     (welltyped:term->bool)
     ((Var:(char)list->type->term) (x2:(char)list) (ty2:type))) /\
    (welltyped:term->bool) (t1:term) /\
    (welltyped:term->bool) (t2:term) [22]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [WELLTYPED_CLAUSES]),21,19,18,17;
    ((welltyped:term->bool)
     ((Var:(char)list->type->term) (x1:(char)list) (ty2:type)) /\
     (welltyped:term->bool)
     ((Var:(char)list->type->term) (x2:(char)list) (ty2:type)) /\
     (typeof:term->type)
     ((Var:(char)list->type->term) (x1:(char)list) (ty2:type)) =
     (typeof:term->type)
     ((Var:(char)list->type->term) (x2:(char)list) (ty2:type))) /\
    (welltyped:term->bool) (t1:term) /\
    (welltyped:term->bool) (t2:term) [23]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [typeof]),21,19,18,17,22;
    (ALL:(term#term->bool)->(term#term)list->bool)
    (\((x:term),(y:term)).
         (welltyped:term->bool) (x:term) /\
         (welltyped:term->bool) (y:term) /\
         (typeof:term->type) (x:term) = (typeof:term->type) (y:term))
    ((CONS:term#term->(term#term)list->(term#term)list)
     ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
      (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
    (env:(term#term)list)) /\
    (welltyped:term->bool) (t1:term) /\
    (welltyped:term->bool) (t2:term) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ALL]),21,19,18,17,23;
    (typeof:term->type) (t1:term) = (typeof:term->type) (t2:term) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),21,20,19,18,17,24;
    (Fun:type->type->type) (ty2:type) ((typeof:term->type) (t1:term)) =
    (Fun:type->type->type) (ty2:type) ((typeof:term->type) (t2:term)) [26]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),21,20,19,18,17,25;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),21,20,19,18,17,26;
  (!(env:(term#term)list) (x1:(char)list) (ty1:type) (x2:(char)list) 
       (ty2:type).
       (ALPHAVARS:(term#term)list->term#term->bool)
       (env:(term#term)list)
       ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
       ==> (ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           (env:(term#term)list) /\
           (welltyped:term->bool)
           ((Var:(char)list->type->term) (x1:(char)list) (ty1:type)) /\
           (welltyped:term->bool)
           ((Var:(char)list->type->term) (x2:(char)list) (ty2:type))
       ==> (ty1:type) = (ty2:type)) /\
  (!(env:(term#term)list) (s1:term) (t1:term) (s2:term) 
       (t2:term).
       ((ALL:(term#term->bool)->(term#term)list->bool)
        (\((x:term),(y:term)).
             (welltyped:term->bool) (x:term) /\
             (welltyped:term->bool) (y:term) /\
             (typeof:term->type) (x:term) =
             (typeof:term->type) (y:term))
        (env:(term#term)list) /\
        (welltyped:term->bool) (s1:term) /\
        (welltyped:term->bool) (s2:term)
        ==> (typeof:term->type) (s1:term) =
            (typeof:term->type) (s2:term)) /\
       ((ALL:(term#term->bool)->(term#term)list->bool)
        (\((x:term),(y:term)).
             (welltyped:term->bool) (x:term) /\
             (welltyped:term->bool) (y:term) /\
             (typeof:term->type) (x:term) =
             (typeof:term->type) (y:term))
        (env:(term#term)list) /\
        (welltyped:term->bool) (t1:term) /\
        (welltyped:term->bool) (t2:term)
        ==> (typeof:term->type) (t1:term) =
            (typeof:term->type) (t2:term))
       ==> (ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           (env:(term#term)list) /\
           (welltyped:term->bool)
           ((Comb:term->term->term) (s1:term) (t1:term)) /\
           (welltyped:term->bool)
           ((Comb:term->term->term) (s2:term) (t2:term))
       ==> (codomain:type->type) ((typeof:term->type) (s1:term)) =
           (codomain:type->type) ((typeof:term->type) (s2:term))) /\
  (!(env:(term#term)list) (x1:(char)list) (ty1:type) (t1:term) 
       (x2:(char)list) (ty2:type) (t2:term).
       (ty1:type) = (ty2:type) /\
       ((ALL:(term#term->bool)->(term#term)list->bool)
        (\((x:term),(y:term)).
             (welltyped:term->bool) (x:term) /\
             (welltyped:term->bool) (y:term) /\
             (typeof:term->type) (x:term) =
             (typeof:term->type) (y:term))
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
          (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
        (env:(term#term)list)) /\
        (welltyped:term->bool) (t1:term) /\
        (welltyped:term->bool) (t2:term)
        ==> (typeof:term->type) (t1:term) =
            (typeof:term->type) (t2:term))
       ==> (ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           (env:(term#term)list) /\
           (welltyped:term->bool)
           ((Abs:(char)list->type->term->term) (x1:(char)list)
            (ty1:type)
           (t1:term)) /\
           (welltyped:term->bool)
           ((Abs:(char)list->type->term->term) (x2:(char)list)
            (ty2:type)
           (t2:term))
       ==> (Fun:type->type->type) (ty1:type)
           ((typeof:term->type) (t1:term)) =
           (Fun:type->type->type) (ty2:type)
           ((typeof:term->type) (t2:term))) [27]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,7,16;
  (!(env:(term#term)list) (x1:(char)list) (ty1:type) (x2:(char)list) 
       (ty2:type).
       (ALPHAVARS:(term#term)list->term#term->bool)
       (env:(term#term)list)
       ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
       ==> (ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           (env:(term#term)list) /\
           (welltyped:term->bool)
           ((FST:term#term->term)
           ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
            (Var:(char)list->type->term) (x2:(char)list) (ty2:type))) /\
           (welltyped:term->bool)
           ((SND:term#term->term)
           ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
            (Var:(char)list->type->term) (x2:(char)list) (ty2:type)))
       ==> (typeof:term->type)
           ((FST:term#term->term)
           ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
            (Var:(char)list->type->term) (x2:(char)list) (ty2:type))) =
           (typeof:term->type)
           ((SND:term#term->term)
           ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
            (Var:(char)list->type->term) (x2:(char)list) (ty2:type)))) /\
  (!(env:(term#term)list) (ty:type).
       (ALL:(term#term->bool)->(term#term)list->bool)
       (\((x:term),(y:term)).
            (welltyped:term->bool) (x:term) /\
            (welltyped:term->bool) (y:term) /\
            (typeof:term->type) (x:term) = (typeof:term->type) (y:term))
       (env:(term#term)list) /\
       (welltyped:term->bool)
       ((FST:term#term->term)
       ((Equal:type->term) (ty:type),(Equal:type->term) (ty:type))) /\
       (welltyped:term->bool)
       ((SND:term#term->term)
       ((Equal:type->term) (ty:type),(Equal:type->term) (ty:type)))
       ==> (typeof:term->type)
           ((FST:term#term->term)
           ((Equal:type->term) (ty:type),(Equal:type->term) (ty:type))) =
           (typeof:term->type)
           ((SND:term#term->term)
           ((Equal:type->term) (ty:type),(Equal:type->term) (ty:type)))) /\
  (!(env:(term#term)list) (ty:type).
       (ALL:(term#term->bool)->(term#term)list->bool)
       (\((x:term),(y:term)).
            (welltyped:term->bool) (x:term) /\
            (welltyped:term->bool) (y:term) /\
            (typeof:term->type) (x:term) = (typeof:term->type) (y:term))
       (env:(term#term)list) /\
       (welltyped:term->bool)
       ((FST:term#term->term)
       ((Select:type->term) (ty:type),(Select:type->term) (ty:type))) /\
       (welltyped:term->bool)
       ((SND:term#term->term)
       ((Select:type->term) (ty:type),(Select:type->term) (ty:type)))
       ==> (typeof:term->type)
           ((FST:term#term->term)
           ((Select:type->term) (ty:type),
            (Select:type->term) (ty:type))) =
           (typeof:term->type)
           ((SND:term#term->term)
           ((Select:type->term) (ty:type),
            (Select:type->term) (ty:type)))) /\
  (!(env:(term#term)list) (s1:term) (t1:term) (s2:term) 
       (t2:term).
       ((ALL:(term#term->bool)->(term#term)list->bool)
        (\((x:term),(y:term)).
             (welltyped:term->bool) (x:term) /\
             (welltyped:term->bool) (y:term) /\
             (typeof:term->type) (x:term) =
             (typeof:term->type) (y:term))
        (env:(term#term)list) /\
        (welltyped:term->bool)
        ((FST:term#term->term) ((s1:term),(s2:term))) /\
        (welltyped:term->bool)
        ((SND:term#term->term) ((s1:term),(s2:term)))
        ==> (typeof:term->type)
            ((FST:term#term->term) ((s1:term),(s2:term))) =
            (typeof:term->type)
            ((SND:term#term->term) ((s1:term),(s2:term)))) /\
       ((ALL:(term#term->bool)->(term#term)list->bool)
        (\((x:term),(y:term)).
             (welltyped:term->bool) (x:term) /\
             (welltyped:term->bool) (y:term) /\
             (typeof:term->type) (x:term) =
             (typeof:term->type) (y:term))
        (env:(term#term)list) /\
        (welltyped:term->bool)
        ((FST:term#term->term) ((t1:term),(t2:term))) /\
        (welltyped:term->bool)
        ((SND:term#term->term) ((t1:term),(t2:term)))
        ==> (typeof:term->type)
            ((FST:term#term->term) ((t1:term),(t2:term))) =
            (typeof:term->type)
            ((SND:term#term->term) ((t1:term),(t2:term))))
       ==> (ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           (env:(term#term)list) /\
           (welltyped:term->bool)
           ((FST:term#term->term)
           ((Comb:term->term->term) (s1:term) (t1:term),
            (Comb:term->term->term) (s2:term) (t2:term))) /\
           (welltyped:term->bool)
           ((SND:term#term->term)
           ((Comb:term->term->term) (s1:term) (t1:term),
            (Comb:term->term->term) (s2:term) (t2:term)))
       ==> (typeof:term->type)
           ((FST:term#term->term)
           ((Comb:term->term->term) (s1:term) (t1:term),
            (Comb:term->term->term) (s2:term) (t2:term))) =
           (typeof:term->type)
           ((SND:term#term->term)
           ((Comb:term->term->term) (s1:term) (t1:term),
            (Comb:term->term->term) (s2:term) (t2:term)))) /\
  (!(env:(term#term)list) (x1:(char)list) (ty1:type) (t1:term) 
       (x2:(char)list) (ty2:type) (t2:term).
       (ty1:type) = (ty2:type) /\
       ((ALL:(term#term->bool)->(term#term)list->bool)
        (\((x:term),(y:term)).
             (welltyped:term->bool) (x:term) /\
             (welltyped:term->bool) (y:term) /\
             (typeof:term->type) (x:term) =
             (typeof:term->type) (y:term))
        ((CONS:term#term->(term#term)list->(term#term)list)
         ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
          (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
        (env:(term#term)list)) /\
        (welltyped:term->bool)
        ((FST:term#term->term) ((t1:term),(t2:term))) /\
        (welltyped:term->bool)
        ((SND:term#term->term) ((t1:term),(t2:term)))
        ==> (typeof:term->type)
            ((FST:term#term->term) ((t1:term),(t2:term))) =
            (typeof:term->type)
            ((SND:term#term->term) ((t1:term),(t2:term))))
       ==> (ALL:(term#term->bool)->(term#term)list->bool)
           (\((x:term),(y:term)).
                (welltyped:term->bool) (x:term) /\
                (welltyped:term->bool) (y:term) /\
                (typeof:term->type) (x:term) =
                (typeof:term->type) (y:term))
           (env:(term#term)list) /\
           (welltyped:term->bool)
           ((FST:term#term->term)
           ((Abs:(char)list->type->term->term) (x1:(char)list)
            (ty1:type)
            (t1:term),
            (Abs:(char)list->type->term->term) (x2:(char)list)
            (ty2:type)
            (t2:term))) /\
           (welltyped:term->bool)
           ((SND:term#term->term)
           ((Abs:(char)list->type->term->term) (x1:(char)list)
            (ty1:type)
            (t1:term),
            (Abs:(char)list->type->term->term) (x2:(char)list)
            (ty2:type)
            (t2:term)))
       ==> (typeof:term->type)
           ((FST:term#term->term)
           ((Abs:(char)list->type->term->term) (x1:(char)list)
            (ty1:type)
            (t1:term),
            (Abs:(char)list->type->term->term) (x2:(char)list)
            (ty2:type)
            (t2:term))) =
           (typeof:term->type)
           ((SND:term#term->term)
           ((Abs:(char)list->type->term->term) (x1:(char)list)
            (ty1:type)
            (t1:term),
            (Abs:(char)list->type->term->term) (x2:(char)list)
            (ty2:type)
            (t2:term)))) [28]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM; typeof]),27;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC RACONV_INDUCT),28;
|miz}));;

let ACONV_TYPE = Miz3_inline.prove
 (`!s t. ACONV s t ==> welltyped s /\ welltyped t ==> (typeof s = typeof t)`,
  ("@binding:Model/syntax.ml:228:4:ACONV_TYPE:0", {miz|!(s:term) (t:term).
    (ACONV:term->term->bool) (s:term) (t:term)
    ==> (welltyped:term->bool) (s:term) /\
        (welltyped:term->bool) (t:term)
    ==> (typeof:term->type) (s:term) = (typeof:term->type) (t:term) [1]
proof
  let s t be term;
  ((RACONV:(term#term)list->term#term->bool) [] ((s:term),(t:term))
   ==> (ALL:(term#term->bool)->(term#term)list->bool)
       (\((x:term),(y:term)).
            (welltyped:term->bool) (x:term) /\
            (welltyped:term->bool) (y:term) /\
            (typeof:term->type) (x:term) = (typeof:term->type) (y:term))
       [] /\
       (welltyped:term->bool)
       ((FST:term#term->term) ((s:term),(t:term))) /\
       (welltyped:term->bool)
       ((SND:term#term->term) ((s:term),(t:term)))
   ==> (typeof:term->type) ((FST:term#term->term) ((s:term),(t:term))) =
       (typeof:term->type) ((SND:term#term->term) ((s:term),(t:term))))
  ==> (ACONV:term->term->bool) (s:term) (t:term)
  ==> (welltyped:term->bool) (s:term) /\
      (welltyped:term->bool) (t:term)
  ==> (typeof:term->type) (s:term) = (typeof:term->type) (t:term) [2]
    by REWRITE_TAC [ACONV; ALL];
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (SPECL [parse_term "[]:(term#term)list"; parse_term "(s:term,t:term)"]
     RACONV_TYPE)),2;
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
  ("@binding:Model/syntax.ml:244:4:TERM_UNION_NONEW:0", {miz|!(l1:(term)list) (l2:(term)list) (x:term).
    (MEM:term->(term)list->bool) (x:term)
    ((TERM_UNION:(term)list->(term)list->(term)list) (l1:(term)list)
    (l2:(term)list))
    ==> (MEM:term->(term)list->bool) (x:term) (l1:(term)list) \/
        (MEM:term->(term)list->bool) (x:term) (l2:(term)list) [1]
proof
  !(l2:(term)list) (x:term).
      (MEM:term->(term)list->bool) (x:term)
      ((TERM_UNION:(term)list->(term)list->(term)list) []
      (l2:(term)list))
      ==> (MEM:term->(term)list->bool) (x:term) [] \/
          (MEM:term->(term)list->bool) (x:term) (l2:(term)list) [2]
    by REWRITE_TAC [TERM_UNION; MEM];
  !(h:term) (t:(term)list).
      (!(l2:(term)list) (x:term).
           (MEM:term->(term)list->bool) (x:term)
           ((TERM_UNION:(term)list->(term)list->(term)list)
            (t:(term)list)
           (l2:(term)list))
           ==> (MEM:term->(term)list->bool) (x:term) (t:(term)list) \/
               (MEM:term->(term)list->bool) (x:term) (l2:(term)list))
      ==> (!(l2:(term)list) (x:term).
               (MEM:term->(term)list->bool) (x:term)
               ((TERM_UNION:(term)list->(term)list->(term)list)
                ((CONS:term->(term)list->(term)list) (h:term)
                (t:(term)list))
               (l2:(term)list))
               ==> (MEM:term->(term)list->bool) (x:term)
                   ((CONS:term->(term)list->(term)list) (h:term)
                   (t:(term)list)) \/
                   (MEM:term->(term)list->bool) (x:term)
                   (l2:(term)list)) [3]
  proof
    let h be term;
    let t be (term)list;
    assume !(l2:(term)list) (x:term).
               (MEM:term->(term)list->bool) (x:term)
               ((TERM_UNION:(term)list->(term)list->(term)list)
                (t:(term)list)
               (l2:(term)list))
               ==> (MEM:term->(term)list->bool) (x:term) (t:(term)list) \/
                   (MEM:term->(term)list->bool) (x:term)
                   (l2:(term)list) [4];
    !(l2:(term)list) (subun:(term)list).
        (TERM_UNION:(term)list->(term)list->(term)list) (t:(term)list)
        (l2:(term)list) =
        (subun:(term)list)
        ==> (!(l2:(term)list) (x:term).
                 (MEM:term->(term)list->bool) (x:term)
                 (if (EX:(term->bool)->(term)list->bool)
                     ((ACONV:term->term->bool) (h:term))
                     ((TERM_UNION:(term)list->(term)list->(term)list)
                      (t:(term)list)
                     (l2:(term)list))
                  then (TERM_UNION:(term)list->(term)list->(term)list)
                       (t:(term)list)
                       (l2:(term)list)
                  else (CONS:term->(term)list->(term)list) (h:term)
                       ((TERM_UNION:(term)list->(term)list->(term)list)
                        (t:(term)list)
                       (l2:(term)list)))
                 ==> ((x:term) = (h:term) \/
                      (MEM:term->(term)list->bool) (x:term)
                      (t:(term)list)) \/
                     (MEM:term->(term)list->bool) (x:term)
                     (l2:(term)list)) [5]
    proof
      let l2 subun be (term)list;
      assume (TERM_UNION:(term)list->(term)list->(term)list)
             (t:(term)list)
             (l2:(term)list) =
             (subun:(term)list) [6];
      !(x:term) (l2':(term)list).
          (MEM:term->(term)list->bool) (x:term)
          (if (EX:(term->bool)->(term)list->bool)
              ((ACONV:term->term->bool) (h:term))
              ((TERM_UNION:(term)list->(term)list->(term)list)
               (t:(term)list)
              (l2':(term)list))
           then (TERM_UNION:(term)list->(term)list->(term)list)
                (t:(term)list)
                (l2':(term)list)
           else (CONS:term->(term)list->(term)list) (h:term)
                ((TERM_UNION:(term)list->(term)list->(term)list)
                 (t:(term)list)
                (l2':(term)list)))
          ==> ((x:term) = (h:term) \/
               (MEM:term->(term)list->bool) (x:term) (t:(term)list)) \/
              (MEM:term->(term)list->bool) (x:term) (l2':(term)list) [7]
      proof
        let x be term;
        let l2' be (term)list;
        (EX:(term->bool)->(term)list->bool)
        ((ACONV:term->term->bool) (h:term))
        ((TERM_UNION:(term)list->(term)list->(term)list) (t:(term)list)
        (l2':(term)list))
        ==> (MEM:term->(term)list->bool) (x:term)
            ((TERM_UNION:(term)list->(term)list->(term)list)
             (t:(term)list)
            (l2':(term)list))
        ==> ((x:term) = (h:term) \/
             (MEM:term->(term)list->bool) (x:term) (t:(term)list)) \/
            (MEM:term->(term)list->bool) (x:term) (l2':(term)list) [8]
        proof
          assume (EX:(term->bool)->(term)list->bool)
                 ((ACONV:term->term->bool) (h:term))
                 ((TERM_UNION:(term)list->(term)list->(term)list)
                  (t:(term)list)
                 (l2':(term)list)) [9];
          (MEM:term->(term)list->bool) (x:term)
          ((TERM_UNION:(term)list->(term)list->(term)list)
           (t:(term)list)
          (l2':(term)list))
          ==> ((x:term) = (h:term) \/
               (MEM:term->(term)list->bool) (x:term) (t:(term)list)) \/
              (MEM:term->(term)list->bool) (x:term) (l2':(term)list) [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ACONV_REFL]),4,6,9;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MEM]),4,6,9,10;
        ~(EX:(term->bool)->(term)list->bool)
         ((ACONV:term->term->bool) (h:term))
         ((TERM_UNION:(term)list->(term)list->(term)list)
          (t:(term)list)
         (l2':(term)list))
        ==> (MEM:term->(term)list->bool) (x:term)
            ((CONS:term->(term)list->(term)list) (h:term)
            ((TERM_UNION:(term)list->(term)list->(term)list)
             (t:(term)list)
            (l2':(term)list)))
        ==> ((x:term) = (h:term) \/
             (MEM:term->(term)list->bool) (x:term) (t:(term)list)) \/
            (MEM:term->(term)list->bool) (x:term) (l2':(term)list) [11]
        proof
          assume ~(EX:(term->bool)->(term)list->bool)
                  ((ACONV:term->term->bool) (h:term))
                  ((TERM_UNION:(term)list->(term)list->(term)list)
                   (t:(term)list)
                  (l2':(term)list)) [12];
          (x:term) = (h:term) \/
          (MEM:term->(term)list->bool) (x:term)
          ((TERM_UNION:(term)list->(term)list->(term)list)
           (t:(term)list)
          (l2':(term)list))
          ==> ((x:term) = (h:term) \/
               (MEM:term->(term)list->bool) (x:term) (t:(term)list)) \/
              (MEM:term->(term)list->bool) (x:term) (l2':(term)list) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ACONV_REFL]),4,6,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MEM]),4,6,12,13;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,6,8,11;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT GEN_TAC),4,6,7;
    !(l2:(term)list) (x:term).
        (MEM:term->(term)list->bool) (x:term)
        (let (subun:(term)list) =
             (TERM_UNION:(term)list->(term)list->(term)list)
             (t:(term)list)
             (l2:(term)list) in
         if (EX:(term->bool)->(term)list->bool)
            ((ACONV:term->term->bool) (h:term))
            (subun:(term)list)
         then (subun:(term)list)
         else (CONS:term->(term)list->(term)list) (h:term)
              (subun:(term)list))
        ==> ((x:term) = (h:term) \/
             (MEM:term->(term)list->bool) (x:term) (t:(term)list)) \/
            (MEM:term->(term)list->bool) (x:term) (l2:(term)list) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (LET_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TERM_UNION; MEM]),4,14;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let TERM_UNION_THM = Miz3_inline.prove
 (`!l1 l2 x. MEM x l1 \/ MEM x l2
             ==> ?y. MEM y (TERM_UNION l1 l2) /\ ACONV x y`,
  ("@binding:Model/syntax.ml:250:4:TERM_UNION_THM:0", {miz|!(l1:(term)list) (l2:(term)list) (x:term).
    (MEM:term->(term)list->bool) (x:term) (l1:(term)list) \/
    (MEM:term->(term)list->bool) (x:term) (l2:(term)list)
    ==> (?(y:term).
             (MEM:term->(term)list->bool) (y:term)
             ((TERM_UNION:(term)list->(term)list->(term)list)
              (l1:(term)list)
             (l2:(term)list)) /\
             (ACONV:term->term->bool) (x:term) (y:term)) [1]
proof
  !(l2:(term)list) (x:term).
      (MEM:term->(term)list->bool) (x:term) (l2:(term)list)
      ==> (?(y:term).
               (MEM:term->(term)list->bool) (y:term) (l2:(term)list) /\
               (ACONV:term->term->bool) (x:term) (y:term)) [2]
    by MESON_TAC [ACONV_REFL];
  !(l2:(term)list) (x:term).
      (MEM:term->(term)list->bool) (x:term) [] \/
      (MEM:term->(term)list->bool) (x:term) (l2:(term)list)
      ==> (?(y:term).
               (MEM:term->(term)list->bool) (y:term)
               ((TERM_UNION:(term)list->(term)list->(term)list) []
               (l2:(term)list)) /\
               (ACONV:term->term->bool) (x:term) (y:term)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TERM_UNION; MEM; GSYM EX_MEM]),2;
  !(h:term) (t:(term)list).
      (!(l2:(term)list) (x:term).
           (MEM:term->(term)list->bool) (x:term) (t:(term)list) \/
           (MEM:term->(term)list->bool) (x:term) (l2:(term)list)
           ==> (?(y:term).
                    (MEM:term->(term)list->bool) (y:term)
                    ((TERM_UNION:(term)list->(term)list->(term)list)
                     (t:(term)list)
                    (l2:(term)list)) /\
                    (ACONV:term->term->bool) (x:term) (y:term)))
      ==> (!(l2:(term)list) (x:term).
               (MEM:term->(term)list->bool) (x:term)
               ((CONS:term->(term)list->(term)list) (h:term)
               (t:(term)list)) \/
               (MEM:term->(term)list->bool) (x:term) (l2:(term)list)
               ==> (?(y:term).
                        (MEM:term->(term)list->bool) (y:term)
                        ((TERM_UNION:(term)list->(term)list->(term)list)
                         ((CONS:term->(term)list->(term)list) (h:term)
                         (t:(term)list))
                        (l2:(term)list)) /\
                        (ACONV:term->term->bool) (x:term) (y:term))) [4]
  proof
    let h be term;
    let t be (term)list;
    assume !(l2:(term)list) (x:term).
               (MEM:term->(term)list->bool) (x:term) (t:(term)list) \/
               (MEM:term->(term)list->bool) (x:term) (l2:(term)list)
               ==> (?(y:term).
                        (MEM:term->(term)list->bool) (y:term)
                        ((TERM_UNION:(term)list->(term)list->(term)list)
                         (t:(term)list)
                        (l2:(term)list)) /\
                        (ACONV:term->term->bool) (x:term) (y:term)) [5];
    !(l2:(term)list) (x:term).
        ((x:term) = (h:term) \/
         (MEM:term->(term)list->bool) (x:term) (t:(term)list)) \/
        (MEM:term->(term)list->bool) (x:term) (l2:(term)list)
        ==> (?(y:term).
                 (MEM:term->(term)list->bool) (y:term)
                 (let (subun:(term)list) =
                      (TERM_UNION:(term)list->(term)list->(term)list)
                      (t:(term)list)
                      (l2:(term)list) in
                  if ?(x:term).
                         (ACONV:term->term->bool) (h:term) (x:term) /\
                         (MEM:term->(term)list->bool) (x:term)
                         (subun:(term)list)
                  then (subun:(term)list)
                  else (CONS:term->(term)list->(term)list) (h:term)
                       (subun:(term)list)) /\
                 (ACONV:term->term->bool) (x:term) (y:term)) [6]
    proof
      let l2 be (term)list;
      let x be term;
      !(subun:(term)list).
          (TERM_UNION:(term)list->(term)list->(term)list)
          (t:(term)list)
          (l2:(term)list) =
          (subun:(term)list)
          ==> ((x:term) = (h:term) \/
               (MEM:term->(term)list->bool) (x:term) (t:(term)list)) \/
              (MEM:term->(term)list->bool) (x:term) (l2:(term)list)
          ==> (?(y:term).
                   (MEM:term->(term)list->bool) (y:term)
                   (if ?(x:term).
                           (ACONV:term->term->bool) (h:term) (x:term) /\
                           (MEM:term->(term)list->bool) (x:term)
                           (subun:(term)list)
                    then (subun:(term)list)
                    else (CONS:term->(term)list->(term)list) (h:term)
                         (subun:(term)list)) /\
                   (ACONV:term->term->bool) (x:term) (y:term)) [7]
      proof
        let subun be (term)list;
        assume (TERM_UNION:(term)list->(term)list->(term)list)
               (t:(term)list)
               (l2:(term)list) =
               (subun:(term)list) [8];
        (?(x:term).
             (ACONV:term->term->bool) (h:term) (x:term) /\
             (MEM:term->(term)list->bool) (x:term) (subun:(term)list))
        ==> ((x:term) = (h:term) \/
             (MEM:term->(term)list->bool) (x:term) (t:(term)list)) \/
            (MEM:term->(term)list->bool) (x:term) (l2:(term)list)
        ==> (?(y:term).
                 (MEM:term->(term)list->bool) (y:term)
                 (subun:(term)list) /\
                 (ACONV:term->term->bool) (x:term) (y:term)) [9]
        proof
          assume ?(x:term).
                     (ACONV:term->term->bool) (h:term) (x:term) /\
                     (MEM:term->(term)list->bool) (x:term)
                     (subun:(term)list) [10];
          (x:term) = (h:term)
          ==> (?(y:term).
                   (MEM:term->(term)list->bool) (y:term)
                   (subun:(term)list) /\
                   (ACONV:term->term->bool) (x:term) (y:term)) [11]
          proof
            assume (x:term) = (h:term) [12];
            ?(y:term).
                (MEM:term->(term)list->bool) (y:term)
                (subun:(term)list) /\
                (ACONV:term->term->bool) (h:term) (y:term) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ACONV_REFL]),5,8,10,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MEM]),5,8,10,12,13;
          (MEM:term->(term)list->bool) (x:term) (t:(term)list)
          ==> (?(y:term).
                   (MEM:term->(term)list->bool) (y:term)
                   (subun:(term)list) /\
                   (ACONV:term->term->bool) (x:term) (y:term)) [14]
          proof
            assume (MEM:term->(term)list->bool) (x:term) (t:(term)list) [15];
            ?(y:term).
                (MEM:term->(term)list->bool) (y:term)
                (subun:(term)list) /\
                (ACONV:term->term->bool) (x:term) (y:term) [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ACONV_REFL]),5,8,10,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MEM]),5,8,10,15,16;
          (MEM:term->(term)list->bool) (x:term) (l2:(term)list)
          ==> (?(y:term).
                   (MEM:term->(term)list->bool) (y:term)
                   (subun:(term)list) /\
                   (ACONV:term->term->bool) (x:term) (y:term)) [17]
          proof
            assume (MEM:term->(term)list->bool) (x:term) (l2:(term)list) [18];
            ?(y:term).
                (MEM:term->(term)list->bool) (y:term)
                (subun:(term)list) /\
                (ACONV:term->term->bool) (x:term) (y:term) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ACONV_REFL]),5,8,10,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MEM]),5,8,10,18,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (STRIP_TAC),5,8,10,11,14,17;
        ~(?(x:term).
              (ACONV:term->term->bool) (h:term) (x:term) /\
              (MEM:term->(term)list->bool) (x:term) (subun:(term)list))
        ==> ((x:term) = (h:term) \/
             (MEM:term->(term)list->bool) (x:term) (t:(term)list)) \/
            (MEM:term->(term)list->bool) (x:term) (l2:(term)list)
        ==> (?(y:term).
                 (MEM:term->(term)list->bool) (y:term)
                 ((CONS:term->(term)list->(term)list) (h:term)
                 (subun:(term)list)) /\
                 (ACONV:term->term->bool) (x:term) (y:term)) [20]
        proof
          assume ~(?(x:term).
                       (ACONV:term->term->bool) (h:term) (x:term) /\
                       (MEM:term->(term)list->bool) (x:term)
                       (subun:(term)list)) [21];
          (x:term) = (h:term)
          ==> (?(y:term).
                   (MEM:term->(term)list->bool) (y:term)
                   ((CONS:term->(term)list->(term)list) (h:term)
                   (subun:(term)list)) /\
                   (ACONV:term->term->bool) (x:term) (y:term)) [22]
          proof
            assume (x:term) = (h:term) [23];
            ?(y:term).
                ((y:term) = (h:term) \/
                 (MEM:term->(term)list->bool) (y:term)
                 (subun:(term)list)) /\
                (ACONV:term->term->bool) (h:term) (y:term) [24]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ACONV_REFL]),5,8,21,23;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MEM]),5,8,21,23,24;
          (MEM:term->(term)list->bool) (x:term) (t:(term)list)
          ==> (?(y:term).
                   (MEM:term->(term)list->bool) (y:term)
                   ((CONS:term->(term)list->(term)list) (h:term)
                   (subun:(term)list)) /\
                   (ACONV:term->term->bool) (x:term) (y:term)) [25]
          proof
            assume (MEM:term->(term)list->bool) (x:term) (t:(term)list) [26];
            ?(y:term).
                ((y:term) = (h:term) \/
                 (MEM:term->(term)list->bool) (y:term)
                 (subun:(term)list)) /\
                (ACONV:term->term->bool) (x:term) (y:term) [27]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ACONV_REFL]),5,8,21,26;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MEM]),5,8,21,26,27;
          (MEM:term->(term)list->bool) (x:term) (l2:(term)list)
          ==> (?(y:term).
                   (MEM:term->(term)list->bool) (y:term)
                   ((CONS:term->(term)list->(term)list) (h:term)
                   (subun:(term)list)) /\
                   (ACONV:term->term->bool) (x:term) (y:term)) [28]
          proof
            assume (MEM:term->(term)list->bool) (x:term) (l2:(term)list) [29];
            ?(y:term).
                ((y:term) = (h:term) \/
                 (MEM:term->(term)list->bool) (y:term)
                 (subun:(term)list)) /\
                (ACONV:term->term->bool) (x:term) (y:term) [30]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ACONV_REFL]),5,8,21,29;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MEM]),5,8,21,29,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (STRIP_TAC),5,8,21,22,25,28;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),5,8,9,20;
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
  ("@binding:Model/syntax.ml:278:4:VFREE_IN_RACONV:0", {miz|!(env:(term#term)list) (p:term#term).
    (RACONV:(term#term)list->term#term->bool) (env:(term#term)list)
    (p:term#term)
    ==> (!(x:(char)list) (ty:type).
             ((VFREE_IN:term->term->bool)
              ((Var:(char)list->type->term) (x:(char)list) (ty:type))
              ((FST:term#term->term) (p:term#term)) /\
              ~(?(y:term).
                    (MEM:term#term->(term#term)list->bool)
                    ((Var:(char)list->type->term) (x:(char)list)
                     (ty:type),
                     (y:term))
                    (env:(term#term)list))) =
             ((VFREE_IN:term->term->bool)
              ((Var:(char)list->type->term) (x:(char)list) (ty:type))
              ((SND:term#term->term) (p:term#term)) /\
              ~(?(y:term).
                    (MEM:term#term->(term#term)list->bool)
                    ((y:term),
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type))
                    (env:(term#term)list)))) [1]
proof
  !(x1:(char)list) (ty1:type) (x2:(char)list) (ty2:type).
      (x1:(char)list) = (x2:(char)list) /\ (ty1:type) = (ty2:type)
      ==> (!(x:(char)list) (ty:type).
               ((x1:(char)list) = (x:(char)list) /\
                (ty1:type) = (ty:type)) =
               ((x2:(char)list) = (x:(char)list) /\
                (ty2:type) = (ty:type))) [2] by MESON_TAC [];
  !(p1:term) (p2:term) (a1:(term#term)list).
      (!(x1:(char)list) (ty1:type) (x2:(char)list) (ty2:type).
           (ALPHAVARS:(term#term)list->term#term->bool)
           (a1:(term#term)list)
           ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
            (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
           ==> (!(x:(char)list) (ty:type).
                    (((x1:(char)list) = (x:(char)list) /\
                      (ty1:type) = (ty:type)) /\
                     ~(?(y:term).
                           (MEM:term#term->(term#term)list->bool)
                           ((Var:(char)list->type->term) (x:(char)list)
                            (ty:type),
                            (y:term))
                           (a1:(term#term)list))) =
                    (((x2:(char)list) = (x:(char)list) /\
                      (ty2:type) = (ty:type)) /\
                     ~(?(y:term).
                           (MEM:term#term->(term#term)list->bool)
                           ((y:term),
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type))
                           (a1:(term#term)list)))))
      ==> (!(x1:(char)list) (ty1:type) (x2:(char)list) (ty2:type).
               (Var:(char)list->type->term) (x1:(char)list) (ty1:type) =
               (p1:term) /\
               (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
               (p2:term) \/
               ~((p1:term) =
                 (Var:(char)list->type->term) (x1:(char)list)
                 (ty1:type)) /\
               ~((p2:term) =
                 (Var:(char)list->type->term) (x2:(char)list)
                 (ty2:type)) /\
               (ALPHAVARS:(term#term)list->term#term->bool)
               (a1:(term#term)list)
               ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
                (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
               ==> (!(x:(char)list) (ty:type).
                        (((x1:(char)list) = (x:(char)list) /\
                          (ty1:type) = (ty:type)) /\
                         ~(?(y:term).
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type) =
                               (p1:term) /\
                               (y:term) = (p2:term) \/
                               (MEM:term#term->(term#term)list->bool)
                               ((Var:(char)list->type->term)
                                (x:(char)list)
                                (ty:type),
                                (y:term))
                               (a1:(term#term)list))) =
                        (((x2:(char)list) = (x:(char)list) /\
                          (ty2:type) = (ty:type)) /\
                         ~(?(y:term).
                               (y:term) = (p1:term) /\
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type) =
                               (p2:term) \/
                               (MEM:term#term->(term#term)list->bool)
                               ((y:term),
                                (Var:(char)list->type->term)
                                (x:(char)list)
                                (ty:type))
                               (a1:(term#term)list))))) [3]
  proof
    let p1 p2 be term;
    let a1 be (term#term)list;
    !(x1:(char)list) (x2:(char)list) (ty1:type) (ty2:type).
    ((ALPHAVARS:(term#term)list->term#term->bool) (a1:(term#term)list)
     ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
      (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
     ==> (!(x:(char)list) (ty:type).
              (((x1:(char)list) = (x:(char)list) /\
                (ty1:type) = (ty:type)) /\
               ~(?(y:term).
                     (MEM:term#term->(term#term)list->bool)
                     ((Var:(char)list->type->term) (x:(char)list)
                      (ty:type),
                      (y:term))
                     (a1:(term#term)list))) =
              (((x2:(char)list) = (x:(char)list) /\
                (ty2:type) = (ty:type)) /\
               ~(?(y:term).
                     (MEM:term#term->(term#term)list->bool)
                     ((y:term),
                      (Var:(char)list->type->term) (x:(char)list)
                      (ty:type))
                     (a1:(term#term)list)))))
    ==> (Var:(char)list->type->term) (x1:(char)list) (ty1:type) =
        (p1:term) /\
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
        (p2:term) \/
        ~((p1:term) =
          (Var:(char)list->type->term) (x1:(char)list) (ty1:type)) /\
        ~((p2:term) =
          (Var:(char)list->type->term) (x2:(char)list) (ty2:type)) /\
        (ALPHAVARS:(term#term)list->term#term->bool)
        (a1:(term#term)list)
        ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
         (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
    ==> (!(x:(char)list) (ty:type).
             (((x1:(char)list) = (x:(char)list) /\
               (ty1:type) = (ty:type)) /\
              ~(?(y:term).
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type) =
                    (p1:term) /\
                    (y:term) = (p2:term) \/
                    (MEM:term#term->(term#term)list->bool)
                    ((Var:(char)list->type->term) (x:(char)list)
                     (ty:type),
                     (y:term))
                    (a1:(term#term)list))) =
             (((x2:(char)list) = (x:(char)list) /\
               (ty2:type) = (ty:type)) /\
              ~(?(y:term).
                    (y:term) = (p1:term) /\
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type) =
                    (p2:term) \/
                    (MEM:term#term->(term#term)list->bool)
                    ((y:term),
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type))
                    (a1:(term#term)list)))) [4]
    proof
      let x1 x2 be (char)list;
      let ty1 ty2 be type;
    qed from MESON_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC)),4;
  (!(x1:(char)list) (ty1:type) (x2:(char)list) (ty2:type).
       (x1:(char)list) = (x2:(char)list) /\ (ty1:type) = (ty2:type)
       ==> (!(x:(char)list) (ty:type).
                ((x1:(char)list) = (x:(char)list) /\
                 (ty1:type) = (ty:type)) =
                ((x2:(char)list) = (x:(char)list) /\
                 (ty2:type) = (ty:type)))) /\
  (!(p1:term) (p2:term) (a1:(term#term)list).
       (!(x1:(char)list) (ty1:type) (x2:(char)list) (ty2:type).
            (ALPHAVARS:(term#term)list->term#term->bool)
            (a1:(term#term)list)
            ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
             (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
            ==> (!(x:(char)list) (ty:type).
                     (((x1:(char)list) = (x:(char)list) /\
                       (ty1:type) = (ty:type)) /\
                      ~(?(y:term).
                            (MEM:term#term->(term#term)list->bool)
                            ((Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type),
                             (y:term))
                            (a1:(term#term)list))) =
                     (((x2:(char)list) = (x:(char)list) /\
                       (ty2:type) = (ty:type)) /\
                      ~(?(y:term).
                            (MEM:term#term->(term#term)list->bool)
                            ((y:term),
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type))
                            (a1:(term#term)list)))))
       ==> (!(x1:(char)list) (ty1:type) (x2:(char)list) (ty2:type).
                (Var:(char)list->type->term) (x1:(char)list) (ty1:type) =
                (p1:term) /\
                (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
                (p2:term) \/
                ~((p1:term) =
                  (Var:(char)list->type->term) (x1:(char)list)
                  (ty1:type)) /\
                ~((p2:term) =
                  (Var:(char)list->type->term) (x2:(char)list)
                  (ty2:type)) /\
                (ALPHAVARS:(term#term)list->term#term->bool)
                (a1:(term#term)list)
                ((Var:(char)list->type->term) (x1:(char)list)
                 (ty1:type),
                 (Var:(char)list->type->term) (x2:(char)list)
                 (ty2:type))
                ==> (!(x:(char)list) (ty:type).
                         (((x1:(char)list) = (x:(char)list) /\
                           (ty1:type) = (ty:type)) /\
                          ~(?(y:term).
                                (Var:(char)list->type->term)
                                (x:(char)list)
                                (ty:type) =
                                (p1:term) /\
                                (y:term) = (p2:term) \/
                                (MEM:term#term->(term#term)list->bool)
                                ((Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type),
                                 (y:term))
                                (a1:(term#term)list))) =
                         (((x2:(char)list) = (x:(char)list) /\
                           (ty2:type) = (ty:type)) /\
                          ~(?(y:term).
                                (y:term) = (p1:term) /\
                                (Var:(char)list->type->term)
                                (x:(char)list)
                                (ty:type) =
                                (p2:term) \/
                                (MEM:term#term->(term#term)list->bool)
                                ((y:term),
                                 (Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type))
                                (a1:(term#term)list)))))) [5]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,3;
  (!(x1:(char)list) (ty1:type) (x2:(char)list) (ty2:type).
       (Var:(char)list->type->term) (x1:(char)list) (ty1:type) =
       (Var:(char)list->type->term) (x2:(char)list) (ty2:type)
       ==> (!(x:(char)list) (ty:type).
                (((x1:(char)list) = (x:(char)list) /\
                  (ty1:type) = (ty:type)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type),
                        (y:term))
                       [])) =
                (((x2:(char)list) = (x:(char)list) /\
                  (ty2:type) = (ty:type)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((y:term),
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                       [])))) /\
  (!(a0:term#term) (a1:(term#term)list).
       (!(x1:(char)list) (ty1:type) (x2:(char)list) (ty2:type).
            (ALPHAVARS:(term#term)list->term#term->bool)
            (a1:(term#term)list)
            ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
             (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
            ==> (!(x:(char)list) (ty:type).
                     (((x1:(char)list) = (x:(char)list) /\
                       (ty1:type) = (ty:type)) /\
                      ~(?(y:term).
                            (MEM:term#term->(term#term)list->bool)
                            ((Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type),
                             (y:term))
                            (a1:(term#term)list))) =
                     (((x2:(char)list) = (x:(char)list) /\
                       (ty2:type) = (ty:type)) /\
                      ~(?(y:term).
                            (MEM:term#term->(term#term)list->bool)
                            ((y:term),
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type))
                            (a1:(term#term)list)))))
       ==> (!(x1:(char)list) (ty1:type) (x2:(char)list) (ty2:type).
                (Var:(char)list->type->term) (x1:(char)list) (ty1:type),
                (Var:(char)list->type->term) (x2:(char)list) (ty2:type) =
                (a0:term#term) \/
                ~((FST:term#term->term) (a0:term#term) =
                  (Var:(char)list->type->term) (x1:(char)list)
                  (ty1:type)) /\
                ~((SND:term#term->term) (a0:term#term) =
                  (Var:(char)list->type->term) (x2:(char)list)
                  (ty2:type)) /\
                (ALPHAVARS:(term#term)list->term#term->bool)
                (a1:(term#term)list)
                ((Var:(char)list->type->term) (x1:(char)list)
                 (ty1:type),
                 (Var:(char)list->type->term) (x2:(char)list)
                 (ty2:type))
                ==> (!(x:(char)list) (ty:type).
                         (((x1:(char)list) = (x:(char)list) /\
                           (ty1:type) = (ty:type)) /\
                          ~(?(y:term).
                                (MEM:term#term->(term#term)list->bool)
                                ((Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type),
                                 (y:term))
                                ((CONS:term#term->(term#term)list->(term#term)list)
                                 (a0:term#term)
                                (a1:(term#term)list)))) =
                         (((x2:(char)list) = (x:(char)list) /\
                           (ty2:type) = (ty:type)) /\
                          ~(?(y:term).
                                (MEM:term#term->(term#term)list->bool)
                                ((y:term),
                                 (Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type))
                                ((CONS:term#term->(term#term)list->(term#term)list)
                                 (a0:term#term)
                                (a1:(term#term)list))))))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEM; FORALL_PAIR_THM; term_INJ; PAIR_EQ]),5;
  (!(x1:(char)list) (ty1:type) (x2:(char)list) (ty2:type).
       (ALPHAVARS:(term#term)list->term#term->bool) []
       ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
       ==> (!(x:(char)list) (ty:type).
                (((x1:(char)list) = (x:(char)list) /\
                  (ty1:type) = (ty:type)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type),
                        (y:term))
                       [])) =
                (((x2:(char)list) = (x:(char)list) /\
                  (ty2:type) = (ty:type)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((y:term),
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                       [])))) /\
  (!(a0:term#term) (a1:(term#term)list).
       (!(x1:(char)list) (ty1:type) (x2:(char)list) (ty2:type).
            (ALPHAVARS:(term#term)list->term#term->bool)
            (a1:(term#term)list)
            ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
             (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
            ==> (!(x:(char)list) (ty:type).
                     (((x1:(char)list) = (x:(char)list) /\
                       (ty1:type) = (ty:type)) /\
                      ~(?(y:term).
                            (MEM:term#term->(term#term)list->bool)
                            ((Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type),
                             (y:term))
                            (a1:(term#term)list))) =
                     (((x2:(char)list) = (x:(char)list) /\
                       (ty2:type) = (ty:type)) /\
                      ~(?(y:term).
                            (MEM:term#term->(term#term)list->bool)
                            ((y:term),
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type))
                            (a1:(term#term)list)))))
       ==> (!(x1:(char)list) (ty1:type) (x2:(char)list) (ty2:type).
                (ALPHAVARS:(term#term)list->term#term->bool)
                ((CONS:term#term->(term#term)list->(term#term)list)
                 (a0:term#term)
                (a1:(term#term)list))
                ((Var:(char)list->type->term) (x1:(char)list)
                 (ty1:type),
                 (Var:(char)list->type->term) (x2:(char)list)
                 (ty2:type))
                ==> (!(x:(char)list) (ty:type).
                         (((x1:(char)list) = (x:(char)list) /\
                           (ty1:type) = (ty:type)) /\
                          ~(?(y:term).
                                (MEM:term#term->(term#term)list->bool)
                                ((Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type),
                                 (y:term))
                                ((CONS:term#term->(term#term)list->(term#term)list)
                                 (a0:term#term)
                                (a1:(term#term)list)))) =
                         (((x2:(char)list) = (x:(char)list) /\
                           (ty2:type) = (ty:type)) /\
                          ~(?(y:term).
                                (MEM:term#term->(term#term)list->bool)
                                ((y:term),
                                 (Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type))
                                ((CONS:term#term->(term#term)list->(term#term)list)
                                 (a0:term#term)
                                (a1:(term#term)list))))))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ALPHAVARS]),6;
  !(env:(term#term)list) (x1:(char)list) (ty1:type) (x2:(char)list) (ty2:type).
      (ALPHAVARS:(term#term)list->term#term->bool)
      (env:(term#term)list)
      ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
       (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
      ==> (!(x:(char)list) (ty:type).
               (((x1:(char)list) = (x:(char)list) /\
                 (ty1:type) = (ty:type)) /\
                ~(?(y:term).
                      (MEM:term#term->(term#term)list->bool)
                      ((Var:(char)list->type->term) (x:(char)list)
                       (ty:type),
                       (y:term))
                      (env:(term#term)list))) =
               (((x2:(char)list) = (x:(char)list) /\
                 (ty2:type) = (ty:type)) /\
                ~(?(y:term).
                      (MEM:term#term->(term#term)list->bool)
                      ((y:term),
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type))
                      (env:(term#term)list)))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC list_INDUCT),7;
  (!(env:(term#term)list) (s1:term) (t1:term) (s2:term) (t2:term).
       (!(x:(char)list) (ty:type).
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (s1:term) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type),
                    (y:term))
                   (env:(term#term)list))) =
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (s2:term) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((y:term),
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                   (env:(term#term)list)))) /\
       (!(x:(char)list) (ty:type).
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (t1:term) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type),
                    (y:term))
                   (env:(term#term)list))) =
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (t2:term) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((y:term),
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                   (env:(term#term)list))))
       ==> (!(x:(char)list) (ty:type).
                (((VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (s1:term) \/
                  (VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (t1:term)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type),
                        (y:term))
                       (env:(term#term)list))) =
                (((VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (s2:term) \/
                  (VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (t2:term)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((y:term),
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                       (env:(term#term)list))))) /\
  (!(env:(term#term)list) (x1:(char)list) (ty1:type) (t1:term) (x2:(char)list) 
       (ty2:type) (t2:term).
       (ty1:type) = (ty2:type) /\
       (!(x:(char)list) (ty:type).
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (t1:term) /\
             ~(?(y:term).
                   ((x:(char)list) = (x1:(char)list) /\
                    (ty:type) = (ty1:type)) /\
                   (y:term) =
                   (Var:(char)list->type->term) (x2:(char)list)
                   (ty2:type) \/
                   (MEM:term#term->(term#term)list->bool)
                   ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type),
                    (y:term))
                   (env:(term#term)list))) =
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (t2:term) /\
             ~(?(y:term).
                   (y:term) =
                   (Var:(char)list->type->term) (x1:(char)list)
                   (ty1:type) /\
                   (x:(char)list) = (x2:(char)list) /\
                   (ty:type) = (ty2:type) \/
                   (MEM:term#term->(term#term)list->bool)
                   ((y:term),
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                   (env:(term#term)list))))
       ==> (!(x:(char)list) (ty:type).
                ((~((x1:(char)list) = (x:(char)list) /\
                    (ty1:type) = (ty:type)) /\
                  (VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (t1:term)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type),
                        (y:term))
                       (env:(term#term)list))) =
                ((~((x2:(char)list) = (x:(char)list) /\
                    (ty2:type) = (ty:type)) /\
                  (VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (t2:term)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((y:term),
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                       (env:(term#term)list))))) [9] from MESON_TAC [];
  (!(env:(term#term)list) (x1:(char)list) (ty1:type) (x2:(char)list) (ty2:type).
       (ALPHAVARS:(term#term)list->term#term->bool)
       (env:(term#term)list)
       ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
       ==> (!(x:(char)list) (ty:type).
                (((x1:(char)list) = (x:(char)list) /\
                  (ty1:type) = (ty:type)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type),
                        (y:term))
                       (env:(term#term)list))) =
                (((x2:(char)list) = (x:(char)list) /\
                  (ty2:type) = (ty:type)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((y:term),
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                       (env:(term#term)list))))) /\
  (!(env:(term#term)list) (s1:term) (t1:term) (s2:term) (t2:term).
       (!(x:(char)list) (ty:type).
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (s1:term) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type),
                    (y:term))
                   (env:(term#term)list))) =
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (s2:term) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((y:term),
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                   (env:(term#term)list)))) /\
       (!(x:(char)list) (ty:type).
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (t1:term) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type),
                    (y:term))
                   (env:(term#term)list))) =
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (t2:term) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((y:term),
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                   (env:(term#term)list))))
       ==> (!(x:(char)list) (ty:type).
                (((VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (s1:term) \/
                  (VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (t1:term)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type),
                        (y:term))
                       (env:(term#term)list))) =
                (((VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (s2:term) \/
                  (VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (t2:term)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((y:term),
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                       (env:(term#term)list))))) /\
  (!(env:(term#term)list) (x1:(char)list) (ty1:type) (t1:term) (x2:(char)list) 
       (ty2:type) (t2:term).
       (ty1:type) = (ty2:type) /\
       (!(x:(char)list) (ty:type).
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (t1:term) /\
             ~(?(y:term).
                   ((x:(char)list) = (x1:(char)list) /\
                    (ty:type) = (ty1:type)) /\
                   (y:term) =
                   (Var:(char)list->type->term) (x2:(char)list)
                   (ty2:type) \/
                   (MEM:term#term->(term#term)list->bool)
                   ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type),
                    (y:term))
                   (env:(term#term)list))) =
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (t2:term) /\
             ~(?(y:term).
                   (y:term) =
                   (Var:(char)list->type->term) (x1:(char)list)
                   (ty1:type) /\
                   (x:(char)list) = (x2:(char)list) /\
                   (ty:type) = (ty2:type) \/
                   (MEM:term#term->(term#term)list->bool)
                   ((y:term),
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                   (env:(term#term)list))))
       ==> (!(x:(char)list) (ty:type).
                ((~((x1:(char)list) = (x:(char)list) /\
                    (ty1:type) = (ty:type)) /\
                  (VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (t1:term)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type),
                        (y:term))
                       (env:(term#term)list))) =
                ((~((x2:(char)list) = (x:(char)list) /\
                    (ty2:type) = (ty:type)) /\
                  (VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (t2:term)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((y:term),
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                       (env:(term#term)list))))) [10]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),8,9;
  (!(env:(term#term)list) (x1:(char)list) (ty1:type) (x2:(char)list) (ty2:type).
       (ALPHAVARS:(term#term)list->term#term->bool)
       (env:(term#term)list)
       ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
       ==> (!(x:(char)list) (ty:type).
                ((Var:(char)list->type->term) (x1:(char)list)
                 (ty1:type) =
                 (Var:(char)list->type->term) (x:(char)list) (ty:type) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type),
                        (y:term))
                       (env:(term#term)list))) =
                ((Var:(char)list->type->term) (x2:(char)list)
                 (ty2:type) =
                 (Var:(char)list->type->term) (x:(char)list) (ty:type) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((y:term),
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                       (env:(term#term)list))))) /\
  (!(env:(term#term)list) (s1:term) (t1:term) (s2:term) (t2:term).
       (!(x:(char)list) (ty:type).
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (s1:term) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type),
                    (y:term))
                   (env:(term#term)list))) =
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (s2:term) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((y:term),
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                   (env:(term#term)list)))) /\
       (!(x:(char)list) (ty:type).
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (t1:term) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type),
                    (y:term))
                   (env:(term#term)list))) =
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (t2:term) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((y:term),
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                   (env:(term#term)list))))
       ==> (!(x:(char)list) (ty:type).
                (((VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (s1:term) \/
                  (VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (t1:term)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type),
                        (y:term))
                       (env:(term#term)list))) =
                (((VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (s2:term) \/
                  (VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (t2:term)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((y:term),
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                       (env:(term#term)list))))) /\
  (!(env:(term#term)list) (x1:(char)list) (ty1:type) (t1:term) (x2:(char)list) 
       (ty2:type) (t2:term).
       (ty1:type) = (ty2:type) /\
       (!(x:(char)list) (ty:type).
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (t1:term) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type),
                    (y:term))
                   ((CONS:term#term->(term#term)list->(term#term)list)
                    ((Var:(char)list->type->term) (x1:(char)list)
                     (ty1:type),
                     (Var:(char)list->type->term) (x2:(char)list)
                     (ty2:type))
                   (env:(term#term)list)))) =
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (t2:term) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((y:term),
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                   ((CONS:term#term->(term#term)list->(term#term)list)
                    ((Var:(char)list->type->term) (x1:(char)list)
                     (ty1:type),
                     (Var:(char)list->type->term) (x2:(char)list)
                     (ty2:type))
                   (env:(term#term)list)))))
       ==> (!(x:(char)list) (ty:type).
                ((~((Var:(char)list->type->term) (x1:(char)list)
                    (ty1:type) =
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type)) /\
                  (VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (t1:term)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type),
                        (y:term))
                       (env:(term#term)list))) =
                ((~((Var:(char)list->type->term) (x2:(char)list)
                    (ty2:type) =
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type)) /\
                  (VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (t2:term)) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((y:term),
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                       (env:(term#term)list))))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PAIR_EQ; term_INJ; MEM]),10;
  (!(env:(term#term)list) (x1:(char)list) (ty1:type) (x2:(char)list) (ty2:type).
       (ALPHAVARS:(term#term)list->term#term->bool)
       (env:(term#term)list)
       ((Var:(char)list->type->term) (x1:(char)list) (ty1:type),
        (Var:(char)list->type->term) (x2:(char)list) (ty2:type))
       ==> (!(x:(char)list) (ty:type).
                ((VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (x:(char)list)
                 (ty:type))
                 ((FST:term#term->term)
                 ((Var:(char)list->type->term) (x1:(char)list)
                  (ty1:type),
                  (Var:(char)list->type->term) (x2:(char)list)
                  (ty2:type))) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type),
                        (y:term))
                       (env:(term#term)list))) =
                ((VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (x:(char)list)
                 (ty:type))
                 ((SND:term#term->term)
                 ((Var:(char)list->type->term) (x1:(char)list)
                  (ty1:type),
                  (Var:(char)list->type->term) (x2:(char)list)
                  (ty2:type))) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((y:term),
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                       (env:(term#term)list))))) /\
  (!(env:(term#term)list) (ty:type) (x:(char)list) (ty':type).
       ((VFREE_IN:term->term->bool)
        ((Var:(char)list->type->term) (x:(char)list) (ty':type))
        ((FST:term#term->term)
        ((Equal:type->term) (ty:type),(Equal:type->term) (ty:type))) /\
        ~(?(y:term).
              (MEM:term#term->(term#term)list->bool)
              ((Var:(char)list->type->term) (x:(char)list) (ty':type),
               (y:term))
              (env:(term#term)list))) =
       ((VFREE_IN:term->term->bool)
        ((Var:(char)list->type->term) (x:(char)list) (ty':type))
        ((SND:term#term->term)
        ((Equal:type->term) (ty:type),(Equal:type->term) (ty:type))) /\
        ~(?(y:term).
              (MEM:term#term->(term#term)list->bool)
              ((y:term),
               (Var:(char)list->type->term) (x:(char)list) (ty':type))
              (env:(term#term)list)))) /\
  (!(env:(term#term)list) (ty:type) (x:(char)list) (ty':type).
       ((VFREE_IN:term->term->bool)
        ((Var:(char)list->type->term) (x:(char)list) (ty':type))
        ((FST:term#term->term)
        ((Select:type->term) (ty:type),(Select:type->term) (ty:type))) /\
        ~(?(y:term).
              (MEM:term#term->(term#term)list->bool)
              ((Var:(char)list->type->term) (x:(char)list) (ty':type),
               (y:term))
              (env:(term#term)list))) =
       ((VFREE_IN:term->term->bool)
        ((Var:(char)list->type->term) (x:(char)list) (ty':type))
        ((SND:term#term->term)
        ((Select:type->term) (ty:type),(Select:type->term) (ty:type))) /\
        ~(?(y:term).
              (MEM:term#term->(term#term)list->bool)
              ((y:term),
               (Var:(char)list->type->term) (x:(char)list) (ty':type))
              (env:(term#term)list)))) /\
  (!(env:(term#term)list) (s1:term) (t1:term) (s2:term) (t2:term).
       (!(x:(char)list) (ty:type).
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             ((FST:term#term->term) ((s1:term),(s2:term))) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type),
                    (y:term))
                   (env:(term#term)list))) =
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             ((SND:term#term->term) ((s1:term),(s2:term))) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((y:term),
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                   (env:(term#term)list)))) /\
       (!(x:(char)list) (ty:type).
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             ((FST:term#term->term) ((t1:term),(t2:term))) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type),
                    (y:term))
                   (env:(term#term)list))) =
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             ((SND:term#term->term) ((t1:term),(t2:term))) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((y:term),
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                   (env:(term#term)list))))
       ==> (!(x:(char)list) (ty:type).
                ((VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (x:(char)list)
                 (ty:type))
                 ((FST:term#term->term)
                 ((Comb:term->term->term) (s1:term) (t1:term),
                  (Comb:term->term->term) (s2:term) (t2:term))) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type),
                        (y:term))
                       (env:(term#term)list))) =
                ((VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (x:(char)list)
                 (ty:type))
                 ((SND:term#term->term)
                 ((Comb:term->term->term) (s1:term) (t1:term),
                  (Comb:term->term->term) (s2:term) (t2:term))) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((y:term),
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                       (env:(term#term)list))))) /\
  (!(env:(term#term)list) (x1:(char)list) (ty1:type) (t1:term) (x2:(char)list) 
       (ty2:type) (t2:term).
       (ty1:type) = (ty2:type) /\
       (!(x:(char)list) (ty:type).
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             ((FST:term#term->term) ((t1:term),(t2:term))) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type),
                    (y:term))
                   ((CONS:term#term->(term#term)list->(term#term)list)
                    ((Var:(char)list->type->term) (x1:(char)list)
                     (ty1:type),
                     (Var:(char)list->type->term) (x2:(char)list)
                     (ty2:type))
                   (env:(term#term)list)))) =
            ((VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             ((SND:term#term->term) ((t1:term),(t2:term))) /\
             ~(?(y:term).
                   (MEM:term#term->(term#term)list->bool)
                   ((y:term),
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                   ((CONS:term#term->(term#term)list->(term#term)list)
                    ((Var:(char)list->type->term) (x1:(char)list)
                     (ty1:type),
                     (Var:(char)list->type->term) (x2:(char)list)
                     (ty2:type))
                   (env:(term#term)list)))))
       ==> (!(x:(char)list) (ty:type).
                ((VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (x:(char)list)
                 (ty:type))
                 ((FST:term#term->term)
                 ((Abs:(char)list->type->term->term) (x1:(char)list)
                  (ty1:type)
                  (t1:term),
                  (Abs:(char)list->type->term->term) (x2:(char)list)
                  (ty2:type)
                  (t2:term))) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type),
                        (y:term))
                       (env:(term#term)list))) =
                ((VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (x:(char)list)
                 (ty:type))
                 ((SND:term#term->term)
                 ((Abs:(char)list->type->term->term) (x1:(char)list)
                  (ty1:type)
                  (t1:term),
                  (Abs:(char)list->type->term->term) (x2:(char)list)
                  (ty2:type)
                  (t2:term))) /\
                 ~(?(y:term).
                       (MEM:term#term->(term#term)list->bool)
                       ((y:term),
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                       (env:(term#term)list))))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [VFREE_IN; term_DISTINCT]),11;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC RACONV_INDUCT),12;
|miz}));;

let VFREE_IN_ACONV = Miz3_inline.prove
 (`!s t x t. ACONV s t ==> (VFREE_IN (Var x ty) s <=> VFREE_IN (Var x ty) t)`,
  ("@binding:Model/syntax.ml:293:4:VFREE_IN_ACONV:0", {miz|parameter ty be type;
!(s:term) (t:?174906) (x:(char)list) (t:term).
    (ACONV:term->term->bool) (s:term) (t:term)
    ==> (VFREE_IN:term->term->bool)
        ((Var:(char)list->type->term) (x:(char)list) (ty:type))
        (s:term) =
        (VFREE_IN:term->term->bool)
        ((Var:(char)list->type->term) (x:(char)list) (ty:type))
        (t:term) [1]
proof
  !(s:term) (t:term) (x:(char)list).
      (ACONV:term->term->bool) (s:term) (t:term)
      ==> (VFREE_IN:term->term->bool)
          ((Var:(char)list->type->term) (x:(char)list) (ty:type))
          (s:term) =
          (VFREE_IN:term->term->bool)
          ((Var:(char)list->type->term) (x:(char)list) (ty:type))
          (t:term) [2]
  proof
    let s t be term;
    let x be (char)list;
    (!(x:(char)list) (ty:type).
     ((VFREE_IN:term->term->bool)
      ((Var:(char)list->type->term) (x:(char)list) (ty:type))
      ((FST:term#term->term) ((s:term),(t:term))) /\
      ~(?(y:term).
            (MEM:term#term->(term#term)list->bool)
            ((Var:(char)list->type->term) (x:(char)list) (ty:type),
             (y:term))
            [])) =
     ((VFREE_IN:term->term->bool)
      ((Var:(char)list->type->term) (x:(char)list) (ty:type))
      ((SND:term#term->term) ((s:term),(t:term))) /\
      ~(?(y:term).
            (MEM:term#term->(term#term)list->bool)
            ((y:term),
             (Var:(char)list->type->term) (x:(char)list) (ty:type))
            [])))
    ==> (VFREE_IN:term->term->bool)
    ((Var:(char)list->type->term) (x:(char)list) (ty:type))
    (s:term) =
    (VFREE_IN:term->term->bool)
    ((Var:(char)list->type->term) (x:(char)list) (ty:type))
    (t:term) [3] by SIMP_TAC [MEM; FST; SND];
    (RACONV:(term#term)list->term#term->bool) [] ((s:term),(t:term))
    ==> (VFREE_IN:term->term->bool)
        ((Var:(char)list->type->term) (x:(char)list) (ty:type))
        (s:term) =
        (VFREE_IN:term->term->bool)
        ((Var:(char)list->type->term) (x:(char)list) (ty:type))
        (t:term) [4]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP VFREE_IN_RACONV))),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ACONV]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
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
  ("@binding:Model/syntax.ml:323:4:VFREE_IN_FINITE:0", {miz|!(t:term).
    (FINITE:(term->bool)->bool)
    {(x:term) | (VFREE_IN:term->term->bool) (x:term) (t:term)} [1]
proof
  ((((/\) :bool->bool->bool)
    (((!) :((char)list->bool)->bool)
     (\(a0 :(char)list).
      (((!) :(type->bool)->bool)
       (\(a1 :type).
        ((FINITE :(term->bool)->bool)
         ((((INSERT) :term->(term->bool)->term->bool)
           (((Var :(char)list->type->term) (a0 :(char)list))
            (a1 :type))) (EMPTY :term->bool))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(type->bool)->bool)
      (\(a :type).
       ((FINITE :(term->bool)->bool)
        ((((INSERT) :term->(term->bool)->term->bool)
          ((Equal :type->term) (a :type))) (EMPTY :term->bool))))))
    ((((/\) :bool->bool->bool)
      (((!) :(type->bool)->bool)
       (\(a :type).
        ((FINITE :(term->bool)->bool)
         ((((INSERT) :term->(term->bool)->term->bool)
           ((Select :type->term) (a :type))) (EMPTY :term->bool))))))
     ((((/\) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(a0 :term).
         (((!) :(term->bool)->bool)
          (\(a1 :term).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((FINITE :(term->bool)->bool)
                ((GSPEC :(term->bool)->term->bool)
                 (\(v :term).
                  (((?) :(term->bool)->bool)
                   (\(x :term).
                    ((((SETSPEC :term->bool->term->bool) (v :term))
                      (((VFREE_IN :term->term->bool) (x :term))
                       (a0 :term))) (x :term))))))))
              ((FINITE :(term->bool)->bool)
               ((GSPEC :(term->bool)->term->bool)
                (\(v :term).
                 (((?) :(term->bool)->bool)
                  (\(x :term).
                   ((((SETSPEC :term->bool->term->bool) (v :term))
                     (((VFREE_IN :term->term->bool) (x :term))
                      (a1 :term))) (x :term)))))))))
            ((FINITE :(term->bool)->bool)
             ((((UNION) :(term->bool)->(term->bool)->term->bool)
               ((GSPEC :(term->bool)->term->bool)
                (\(v :term).
                 (((?) :(term->bool)->bool)
                  (\(x :term).
                   ((((SETSPEC :term->bool->term->bool) (v :term))
                     (((VFREE_IN :term->term->bool) (x :term))
                      (a0 :term))) (x :term)))))))
              ((GSPEC :(term->bool)->term->bool)
               (\(v :term).
                (((?) :(term->bool)->bool)
                 (\(x :term).
                  ((((SETSPEC :term->bool->term->bool) (v :term))
                    (((VFREE_IN :term->term->bool) (x :term))
                     (a1 :term))) (x :term))))))))))))))
      (((!) :((char)list->bool)->bool)
       (\(a0 :(char)list).
        (((!) :(type->bool)->bool)
         (\(a1 :type).
          (((!) :(term->bool)->bool)
           (\(a2 :term).
            ((((==>) :bool->bool->bool)
              ((FINITE :(term->bool)->bool)
               ((GSPEC :(term->bool)->term->bool)
                (\(v :term).
                 (((?) :(term->bool)->bool)
                  (\(x :term).
                   ((((SETSPEC :term->bool->term->bool) (v :term))
                     (((VFREE_IN :term->term->bool) (x :term))
                      (a2 :term))) (x :term))))))))
             ((FINITE :(term->bool)->bool)
              ((((INTER) :(term->bool)->(term->bool)->term->bool)
                ((GSPEC :(term->bool)->term->bool)
                 (\(v :term).
                  (((?) :(term->bool)->bool)
                   (\(x :term).
                    ((((SETSPEC :term->bool->term->bool) (v :term))
                      (((~) :bool->bool)
                       ((((=) :term->term->bool)
                         (((Var :(char)list->type->term)
                           (a0 :(char)list)) (a1 :type))) (x :term))))
                     (x :term)))))))
               ((GSPEC :(term->bool)->term->bool)
                (\(v :term).
                 (((?) :(term->bool)->bool)
                  (\(x :term).
                   ((((SETSPEC :term->bool->term->bool) (v :term))
                     (((VFREE_IN :term->term->bool) (x :term))
                      (a2 :term))) (x :term))))))))))))))))))) [2]
    by SIMP_TAC [FINITE_INSERT; FINITE_RULES; FINITE_UNION; FINITE_INTER];
  (!(a0:(char)list) (a1:type).
       (FINITE:(term->bool)->bool)
       {(x:term) | (Var:(char)list->type->term) (a0:(char)list)
                   (a1:type) =
                   (x:term)}) /\
  (!(a:type).
       (FINITE:(term->bool)->bool)
       {(x:term) | (Equal:type->term) (a:type) = (x:term)}) /\
  (!(a:type).
       (FINITE:(term->bool)->bool)
       {(x:term) | (Select:type->term) (a:type) = (x:term)}) /\
  (!(a0:term) (a1:term).
       (FINITE:(term->bool)->bool)
       {(x:term) | (VFREE_IN:term->term->bool) (x:term) (a0:term)} /\
       (FINITE:(term->bool)->bool)
       {(x:term) | (VFREE_IN:term->term->bool) (x:term) (a1:term)}
       ==> (FINITE:(term->bool)->bool)
           {(x:term) | (VFREE_IN:term->term->bool) (x:term) (a0:term) \/
                       (VFREE_IN:term->term->bool) (x:term) (a1:term)}) /\
  (!(a0:(char)list) (a1:type) (a2:term).
       (FINITE:(term->bool)->bool)
       {(x:term) | (VFREE_IN:term->term->bool) (x:term) (a2:term)}
       ==> (FINITE:(term->bool)->bool)
           {(x:term) | ~((Var:(char)list->type->term) (a0:(char)list)
                         (a1:type) =
                         (x:term)) /\
                       (VFREE_IN:term->term->bool) (x:term) (a2:term)}) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [SET_RULE (parse_term "{x | a = x} = {a}");
  SET_RULE (parse_term "{x | P x \\/ Q x} = {x | P x} UNION {x | Q x}");
  SET_RULE (parse_term "{x | P x /\\ Q x} = {x | P x} INTER {x | Q x}")]),2;
  (!(a0:(char)list) (a1:type).
       (FINITE:(term->bool)->bool)
       {(x:term) | (VFREE_IN:term->term->bool) (x:term)
                   ((Var:(char)list->type->term) (a0:(char)list)
                   (a1:type))}) /\
  (!(a:type).
       (FINITE:(term->bool)->bool)
       {(x:term) | (VFREE_IN:term->term->bool) (x:term)
                   ((Equal:type->term) (a:type))}) /\
  (!(a:type).
       (FINITE:(term->bool)->bool)
       {(x:term) | (VFREE_IN:term->term->bool) (x:term)
                   ((Select:type->term) (a:type))}) /\
  (!(a0:term) (a1:term).
       (FINITE:(term->bool)->bool)
       {(x:term) | (VFREE_IN:term->term->bool) (x:term) (a0:term)} /\
       (FINITE:(term->bool)->bool)
       {(x:term) | (VFREE_IN:term->term->bool) (x:term) (a1:term)}
       ==> (FINITE:(term->bool)->bool)
           {(x:term) | (VFREE_IN:term->term->bool) (x:term)
                       ((Comb:term->term->term) (a0:term) (a1:term))}) /\
  (!(a0:(char)list) (a1:type) (a2:term).
       (FINITE:(term->bool)->bool)
       {(x:term) | (VFREE_IN:term->term->bool) (x:term) (a2:term)}
       ==> (FINITE:(term->bool)->bool)
           {(x:term) | (VFREE_IN:term->term->bool) (x:term)
                       ((Abs:(char)list->type->term->term)
                        (a0:(char)list)
                        (a1:type)
                       (a2:term))}) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [VFREE_IN]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),4;
|miz}));;

let VFREE_IN_FINITE_ALT = Miz3_inline.prove
 (`!t ty. FINITE {x | VFREE_IN (Var x ty) t}`,
  ("@binding:Model/syntax.ml:331:4:VFREE_IN_FINITE_ALT:0", {miz|!(t:term) (ty:type).
    (FINITE:((char)list->bool)->bool)
    {(x:(char)list) | (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (x:(char)list)
                      (ty:type))
                      (t:term)} [1]
proof
  !(ty:type) (t:term).
      (FINITE:((char)list->bool)->bool)
      {(x:(char)list) | (VFREE_IN:term->term->bool)
                        ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                        (t:term)} [2]
  proof
    let ty be type;
    let t be term;
    !(x:(char)list).
        (VFREE_IN:term->term->bool)
        ((Var:(char)list->type->term) (x:(char)list) (ty:type))
        (t:term)
        ==> (?(x':term).
                 (x:(char)list) =
                 (\((Var:(char)list->type->term) (x:(char)list)
                    (ty:type)).
                      (x:(char)list))
                 (x':term) /\
                 (VFREE_IN:term->term->bool) (x':term) (t:term)) [3]
    proof
      let x be (char)list;
      (VFREE_IN:term->term->bool)
      ((Var:(char)list->type->term) (x:(char)list) (ty:type))
      (t:term)
      ==> (?(x':term).
               (x:(char)list) =
               (\((Var:(char)list->type->term) (x:(char)list) (ty:type)).
                    (x:(char)list))
               (x':term) /\
               (VFREE_IN:term->term->bool) (x':term) (t:term)) [4]
      proof
        assume (VFREE_IN:term->term->bool)
               ((Var:(char)list->type->term) (x:(char)list) (ty:type))
               (t:term) [5];
        (x:(char)list) = (x:(char)list) /\
        (VFREE_IN:term->term->bool)
        ((Var:(char)list->type->term) (x:(char)list) (ty:type))
        (t:term) [6] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),5;
        (x:(char)list) =
        (\((Var:(char)list->type->term) (x:(char)list) (ty:type)).
             (x:(char)list))
        ((Var:(char)list->type->term) (x:(char)list) (ty:type)) /\
        (VFREE_IN:term->term->bool)
        ((Var:(char)list->type->term) (x:(char)list) (ty:type))
        (t:term) [7]
          by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV)),5,6;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "Var x ty")),5,7;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),4;
    {(x:(char)list) | (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (x:(char)list)
                      (ty:type))
                      (t:term)} SUBSET
    (IMAGE:(term->(char)list)->(term->bool)->(char)list->bool)
    (\((Var:(char)list->type->term) (x:(char)list) (ty:type)).
         (x:(char)list))
    {(x:term) | (VFREE_IN:term->term->bool) (x:term) (t:term)} [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; IN_IMAGE; IN_ELIM_THM]),3;
    ((((/\) :bool->bool->bool)
    ((FINITE :((char)list->bool)->bool)
     (((IMAGE :(term->(char)list)->(term->bool)->(char)list->bool)
       ((GABS :((term->(char)list)->bool)->term->(char)list)
        (\(f :term->(char)list).
         (((!) :((char)list->bool)->bool)
          (\(x :(char)list).
           (((!) :(type->bool)->bool)
            (\(ty :type).
             (((GEQ :(char)list->(char)list->bool)
               ((f :term->(char)list)
                (((Var :(char)list->type->term) (x :(char)list))
                 (ty :type)))) (x :(char)list)))))))))
      ((GSPEC :(term->bool)->term->bool)
       (\(v :term).
        (((?) :(term->bool)->bool)
         (\(x :term).
          ((((SETSPEC :term->bool->term->bool) (v :term))
            (((VFREE_IN :term->term->bool) (x :term)) (t :term)))
           (x :term)))))))))
    ((((SUBSET) :((char)list->bool)->((char)list->bool)->bool)
     ((GSPEC :((char)list->bool)->(char)list->bool)
      (\(v :(char)list).
       (((?) :((char)list->bool)->bool)
        (\(x :(char)list).
         ((((SETSPEC :(char)list->bool->(char)list->bool)
            (v :(char)list))
           (((VFREE_IN :term->term->bool)
             (((Var :(char)list->type->term) (x :(char)list))
              (ty :type))) (t :term))) (x :(char)list)))))))
    (((IMAGE :(term->(char)list)->(term->bool)->(char)list->bool)
      ((GABS :((term->(char)list)->bool)->term->(char)list)
       (\(f :term->(char)list).
        (((!) :((char)list->bool)->bool)
         (\(x :(char)list).
          (((!) :(type->bool)->bool)
           (\(ty :type).
            (((GEQ :(char)list->(char)list->bool)
              ((f :term->(char)list)
               (((Var :(char)list->type->term) (x :(char)list))
                (ty :type)))) (x :(char)list)))))))))
     ((GSPEC :(term->bool)->term->bool)
      (\(v :term).
       (((?) :(term->bool)->bool)
        (\(x :term).
         ((((SETSPEC :term->bool->term->bool) (v :term))
           (((VFREE_IN :term->term->bool) (x :term)) (t :term)))
          (x :term))))))))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [VFREE_IN_FINITE; FINITE_IMAGE]),8;
    ?(t':(char)list->bool).
        (FINITE:((char)list->bool)->bool) (t':(char)list->bool) /\
        {(x:(char)list) | (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (x:(char)list)
                          (ty:type))
                          (t:term)} SUBSET
        (t':(char)list->bool) [10]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "IMAGE (\\(Var x ty). x) {x | VFREE_IN x t}")),9;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_SUBSET),10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let VARIANT_EXISTS = Miz3_inline.prove
 (`!t x:string ty. ?x'. ~(VFREE_IN (Var x' ty) t)`,
  ("@binding:Model/syntax.ml:341:4:VARIANT_EXISTS:0", {miz|!(t:term) (x:(char)list) (ty:type).
    ?(x':(char)list).
        ~(VFREE_IN:term->term->bool)
         ((Var:(char)list->type->term) (x':(char)list) (ty:type))
         (t:term) [1]
proof
  !(ty:type) (t:term).
      ?(x':(char)list).
          ~(VFREE_IN:term->term->bool)
           ((Var:(char)list->type->term) (x':(char)list) (ty:type))
           (t:term) [2]
  proof
    let ty be type;
    let t be term;
    ~((:(char)list) DIFF
    {(x:(char)list) | (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                    (t:term)} =
    {})
    ==> (?(x':(char)list).
         ~(VFREE_IN:term->term->bool)
          ((Var:(char)list->type->term) (x':(char)list) (ty:type))
          (t:term)) [3]
      by REWRITE_TAC [GSYM MEMBER_NOT_EMPTY; IN_DIFF; IN_ELIM_THM; IN_UNIV];
    (INFINITE:((char)list->bool)->bool)
    ((:(char)list) DIFF
     {(x:(char)list) | (VFREE_IN:term->term->bool)
                       ((Var:(char)list->type->term) (x:(char)list)
                       (ty:type))
                       (t:term)})
    ==> (?(x':(char)list).
             ~(VFREE_IN:term->term->bool)
              ((Var:(char)list->type->term) (x':(char)list) (ty:type))
              (t:term)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP INFINITE_NONEMPTY))),3;
    (INFINITE:((char)list->bool)->bool) (:(char)list) /\
    (FINITE:((char)list->bool)->bool)
    {(x:(char)list) | (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (x:(char)list)
                      (ty:type))
                      (t:term)}
    ==> (?(x':(char)list).
             ~(VFREE_IN:term->term->bool)
              ((Var:(char)list->type->term) (x':(char)list) (ty:type))
              (t:term)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP INFINITE_DIFF_FINITE))),4;
    (FINITE:((char)list->bool)->bool)
    {(x:(char)list) | (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (x:(char)list)
                      (ty:type))
                      (t:term)}
    ==> (?(x':(char)list).
             ~(VFREE_IN:term->term->bool)
              ((Var:(char)list->type->term) (x':(char)list) (ty:type))
              (t:term)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (CONJ string_INFINITE))),5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (SPECL [parse_term "t:term"; parse_term "ty:type"] VFREE_IN_FINITE_ALT)),6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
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
  ("@binding:Model/syntax.ml:375:4:VSUBST_HAS_TYPE:0", {miz|!(tm:term) (ty:type) (ilist:(term#term)list).
    (tm:term) has_type (ty:type) /\
    (!(s:term) (s':term).
         (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
         (ilist:(term#term)list)
         ==> (?(x:(char)list) (ty:type).
                  (s:term) =
                  (Var:(char)list->type->term) (x:(char)list) (ty:type) /\
                  (s':term) has_type (ty:type)))
    ==> (VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
        (tm:term) has_type
        (ty:type) [1]
proof
  !(x:(char)list) (ty:type) (tty:type) (ilist:(term#term)list).
      (Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
      (tty:type) /\
      (!(s:term) (s':term).
           (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
           (ilist:(term#term)list)
           ==> (?(x:(char)list) (ty:type).
                    (s:term) =
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type) /\
                    (s':term) has_type (ty:type)))
      ==> (REV_ASSOCD:term->(term#term)list->term->term)
          ((Var:(char)list->type->term) (x:(char)list) (ty:type))
          (ilist:(term#term)list)
          ((Var:(char)list->type->term) (x:(char)list) (ty:type)) has_type
          (tty:type) [2]
  proof
    let x be (char)list;
    let ty tty be type;
    (Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
    (tty:type)
    ==> (!(p1:term) (p2:term) (a1:(term#term)list).
             ((Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
              (tty:type) /\
              (!(s:term) (s':term).
                   (MEM:term#term->(term#term)list->bool)
                   ((s':term),(s:term))
                   (a1:(term#term)list)
                   ==> (?(x:(char)list) (ty:type).
                            (s:term) =
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type) /\
                            (s':term) has_type (ty:type)))
              ==> (REV_ASSOCD:term->(term#term)list->term->term)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (a1:(term#term)list)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type)) has_type
                  (tty:type))
             ==> (Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
                 (tty:type) /\
                 (?(x:(char)list) (ty:type).
                      (p2:term) =
                      (Var:(char)list->type->term) (x:(char)list)
                      (ty:type) /\
                      (p1:term) has_type (ty:type)) /\
                 (!(s:term) (s':term).
                      (MEM:term#term->(term#term)list->bool)
                      ((s':term),(s:term))
                      (a1:(term#term)list)
                      ==> (?(x:(char)list) (ty:type).
                               (s:term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type) /\
                               (s':term) has_type (ty:type)))
             ==> (if (p2:term) =
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type)
                  then (p1:term)
                  else (REV_ASSOCD:term->(term#term)list->term->term)
                       ((Var:(char)list->type->term) (x:(char)list)
                       (ty:type))
                       (a1:(term#term)list)
                       ((Var:(char)list->type->term) (x:(char)list)
                       (ty:type))) has_type
                 (tty:type)) [3]
    proof
      assume (Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
             (tty:type) [4];
      !(u:term) (s:term) (ilist:(term#term)list).
          ((!(s:term) (s':term).
                (MEM:term#term->(term#term)list->bool)
                ((s':term),(s:term))
                (ilist:(term#term)list)
                ==> (?(x:(char)list) (ty:type).
                         (s:term) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type) /\
                         (s':term) has_type (ty:type)))
           ==> (REV_ASSOCD:term->(term#term)list->term->term)
               ((Var:(char)list->type->term) (x:(char)list) (ty:type))
               (ilist:(term#term)list)
               ((Var:(char)list->type->term) (x:(char)list) (ty:type)) has_type
               (ty:type))
          ==> (?(x:(char)list) (ty:type).
                   (u:term) =
                   (Var:(char)list->type->term) (x:(char)list)
                   (ty:type) /\
                   (s:term) has_type (ty:type)) /\
              (!(s:term) (s':term).
                   (MEM:term#term->(term#term)list->bool)
                   ((s':term),(s:term))
                   (ilist:(term#term)list)
                   ==> (?(x:(char)list) (ty:type).
                            (s:term) =
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type) /\
                            (s':term) has_type (ty:type)))
          ==> (if (u:term) =
                  (Var:(char)list->type->term) (x:(char)list) (ty:type)
               then (s:term)
               else (REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                    (ilist:(term#term)list)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type))) has_type
              (ty:type) [5]
      proof
        let u s be term;
        let ilist be (term#term)list;
        ((!(s:term) (s':term).
              (MEM:term#term->(term#term)list->bool)
              ((s':term),(s:term))
              (ilist:(term#term)list)
              ==> (?(x:(char)list) (ty:type).
                       (s:term) =
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type) /\
                       (s':term) has_type (ty:type)))
         ==> (REV_ASSOCD:term->(term#term)list->term->term)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (ilist:(term#term)list)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type)) has_type
             (ty:type))
        ==> (?(x:(char)list) (ty:type).
                 (u:term) =
                 (Var:(char)list->type->term) (x:(char)list) (ty:type) /\
                 (s:term) has_type (ty:type)) /\
            (!(s:term) (s':term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (ilist:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type) /\
                          (s':term) has_type (ty:type)))
        ==> (if (u:term) =
                (Var:(char)list->type->term) (x:(char)list) (ty:type)
             then (s:term)
             else (REV_ASSOCD:term->(term#term)list->term->term)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (ilist:(term#term)list)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))) has_type
            (ty:type) [6]
        proof
          assume (!(s:term) (s':term).
                      (MEM:term#term->(term#term)list->bool)
                      ((s':term),(s:term))
                      (ilist:(term#term)list)
                      ==> (?(x:(char)list) (ty:type).
                               (s:term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type) /\
                               (s':term) has_type (ty:type)))
                 ==> (REV_ASSOCD:term->(term#term)list->term->term)
                     ((Var:(char)list->type->term) (x:(char)list)
                     (ty:type))
                     (ilist:(term#term)list)
                     ((Var:(char)list->type->term) (x:(char)list)
                     (ty:type)) has_type
                     (ty:type) [7];
          (!(s:term) (s':term).
               (MEM:term#term->(term#term)list->bool)
               ((s':term),(s:term))
               (ilist:(term#term)list)
               ==> (?(x:(char)list) (ty:type).
                        (s:term) =
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type) /\
                        (s':term) has_type (ty:type)))
          ==> (?(x:(char)list) (ty:type).
                   (u:term) =
                   (Var:(char)list->type->term) (x:(char)list)
                   (ty:type) /\
                   (s:term) has_type (ty:type))
          ==> (if (u:term) =
                  (Var:(char)list->type->term) (x:(char)list) (ty:type)
               then (s:term)
               else (REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                    (ilist:(term#term)list)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type))) has_type
              (ty:type) [8]
          proof
            assume !(s:term) (s':term).
                       (MEM:term#term->(term#term)list->bool)
                       ((s':term),(s:term))
                       (ilist:(term#term)list)
                       ==> (?(x:(char)list) (ty:type).
                                (s:term) =
                                (Var:(char)list->type->term)
                                (x:(char)list)
                                (ty:type) /\
                                (s':term) has_type (ty:type)) [9];
            assume ?(x:(char)list) (ty:type).
                       (u:term) =
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type) /\
                       (s:term) has_type (ty:type) [10];
            !(y:(char)list).
                (?(ty:type).
                     (u:term) =
                     (Var:(char)list->type->term) (y:(char)list)
                     (ty:type) /\
                     (s:term) has_type (ty:type))
                ==> (if (u:term) =
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type)
                     then (s:term)
                     else (REV_ASSOCD:term->(term#term)list->term->term)
                          ((Var:(char)list->type->term) (x:(char)list)
                          (ty:type))
                          (ilist:(term#term)list)
                          ((Var:(char)list->type->term) (x:(char)list)
                          (ty:type))) has_type
                    (ty:type) [11]
            proof
              let y be (char)list;
              !(aty:type).
                  (u:term) =
                  (Var:(char)list->type->term) (y:(char)list)
                  (aty:type) /\
                  (s:term) has_type (aty:type)
                  ==> (if (u:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)
                       then (s:term)
                       else (REV_ASSOCD:term->(term#term)list->term->term)
                            ((Var:(char)list->type->term)
                             (x:(char)list)
                            (ty:type))
                            (ilist:(term#term)list)
                            ((Var:(char)list->type->term)
                             (x:(char)list)
                            (ty:type))) has_type
                      (ty:type) [12]
              proof
                let aty be type;
                (s:term) has_type (aty:type)
                ==> (if (Var:(char)list->type->term) (y:(char)list)
                        (aty:type) =
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type)
                     then (s:term)
                     else (REV_ASSOCD:term->(term#term)list->term->term)
                          ((Var:(char)list->type->term) (x:(char)list)
                          (ty:type))
                          (ilist:(term#term)list)
                          ((Var:(char)list->type->term) (x:(char)list)
                          (ty:type))) has_type
                    (ty:type) [13]
                proof
                  assume (s:term) has_type (aty:type) [14];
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
      !(p1:term) (p2:term) (a1:(term#term)list).
          ((!(s:term) (s':term).
                (MEM:term#term->(term#term)list->bool)
                ((s':term),(s:term))
                (a1:(term#term)list)
                ==> (?(x:(char)list) (ty:type).
                         (s:term) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type) /\
                         (s':term) has_type (ty:type)))
           ==> (REV_ASSOCD:term->(term#term)list->term->term)
               ((Var:(char)list->type->term) (x:(char)list) (ty:type))
               (a1:(term#term)list)
               ((Var:(char)list->type->term) (x:(char)list) (ty:type)) has_type
               (ty:type))
          ==> (?(x:(char)list) (ty:type).
                   (p2:term) =
                   (Var:(char)list->type->term) (x:(char)list)
                   (ty:type) /\
                   (p1:term) has_type (ty:type)) /\
              (!(s:term) (s':term).
                   (MEM:term#term->(term#term)list->bool)
                   ((s':term),(s:term))
                   (a1:(term#term)list)
                   ==> (?(x:(char)list) (ty:type).
                            (s:term) =
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type) /\
                            (s':term) has_type (ty:type)))
          ==> (if (p2:term) =
                  (Var:(char)list->type->term) (x:(char)list) (ty:type)
               then (p1:term)
               else (REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                    (a1:(term#term)list)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type))) has_type
              (ty:type) [15] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "s:term";
  parse_term "u:term";
  parse_term "ilist:(term#term)list"]),5;
      (ty:type) = (tty:type)
      ==> (!(p1:term) (p2:term) (a1:(term#term)list).
               ((!(s:term) (s':term).
                     (MEM:term#term->(term#term)list->bool)
                     ((s':term),(s:term))
                     (a1:(term#term)list)
                     ==> (?(x:(char)list) (ty:type).
                              (s:term) =
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type) /\
                              (s':term) has_type (ty:type)))
                ==> (REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                    (a1:(term#term)list)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type)) has_type
                    (tty:type))
               ==> (?(x:(char)list) (ty:type).
                        (p2:term) =
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type) /\
                        (p1:term) has_type (ty:type)) /\
                   (!(s:term) (s':term).
                        (MEM:term#term->(term#term)list->bool)
                        ((s':term),(s:term))
                        (a1:(term#term)list)
                        ==> (?(x:(char)list) (ty:type).
                                 (s:term) =
                                 (Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type) /\
                                 (s':term) has_type (ty:type)))
               ==> (if (p2:term) =
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type)
                    then (p1:term)
                    else (REV_ASSOCD:term->(term#term)list->term->term)
                         ((Var:(char)list->type->term) (x:(char)list)
                         (ty:type))
                         (a1:(term#term)list)
                         ((Var:(char)list->type->term) (x:(char)list)
                         (ty:type))) has_type
                   (tty:type)) [16]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),15;
      (?(n:(char)list). (x:(char)list) = (n:(char)list)) /\
      (ty:type) = (tty:type)
      ==> (!(p1:term) (p2:term) (a1:(term#term)list).
               ((!(s:term) (s':term).
                     (MEM:term#term->(term#term)list->bool)
                     ((s':term),(s:term))
                     (a1:(term#term)list)
                     ==> (?(x:(char)list) (ty:type).
                              (s:term) =
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type) /\
                              (s':term) has_type (ty:type)))
                ==> (REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                    (a1:(term#term)list)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type)) has_type
                    (tty:type))
               ==> (?(x:(char)list) (ty:type).
                        (p2:term) =
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type) /\
                        (p1:term) has_type (ty:type)) /\
                   (!(s:term) (s':term).
                        (MEM:term#term->(term#term)list->bool)
                        ((s':term),(s:term))
                        (a1:(term#term)list)
                        ==> (?(x:(char)list) (ty:type).
                                 (s:term) =
                                 (Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type) /\
                                 (s':term) has_type (ty:type)))
               ==> (if (p2:term) =
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type)
                    then (p1:term)
                    else (REV_ASSOCD:term->(term#term)list->term->term)
                         ((Var:(char)list->type->term) (x:(char)list)
                         (ty:type))
                         (a1:(term#term)list)
                         ((Var:(char)list->type->term) (x:(char)list)
                         (ty:type))) has_type
                   (tty:type)) [17]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM EXISTS_REFL]),16;
      (?(n:(char)list).
           (Var:(char)list->type->term) (x:(char)list) (ty:type) =
           (Var:(char)list->type->term) (n:(char)list) (tty:type)) \/
      (?(ty':type).
           (Var:(char)list->type->term) (x:(char)list) (ty:type) =
           (Equal:type->term) (ty':type) /\
           (tty:type) =
           (Fun:type->type->type) (ty':type)
           ((Fun:type->type->type) (ty':type) (Bool:type))) \/
      (?(ty':type).
           (Var:(char)list->type->term) (x:(char)list) (ty:type) =
           (Select:type->term) (ty':type) /\
           (tty:type) =
           (Fun:type->type->type)
           ((Fun:type->type->type) (ty':type) (Bool:type))
           (ty':type)) \/
      (?(s:term) (t:term) (dty:type).
           (Var:(char)list->type->term) (x:(char)list) (ty:type) =
           (Comb:term->term->term) (s:term) (t:term) /\
           (s:term) has_type
           (Fun:type->type->type) (dty:type) (tty:type) /\
           (t:term) has_type (dty:type)) \/
      (?(n:(char)list) (dty:type) (t:term) (rty:type).
           (Var:(char)list->type->term) (x:(char)list) (ty:type) =
           (Abs:(char)list->type->term->term) (n:(char)list) (dty:type)
           (t:term) /\
           (tty:type) = (Fun:type->type->type) (dty:type) (rty:type) /\
           (t:term) has_type (rty:type))
      ==> (!(p1:term) (p2:term) (a1:(term#term)list).
               ((!(s:term) (s':term).
                     (MEM:term#term->(term#term)list->bool)
                     ((s':term),(s:term))
                     (a1:(term#term)list)
                     ==> (?(x:(char)list) (ty:type).
                              (s:term) =
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type) /\
                              (s':term) has_type (ty:type)))
                ==> (REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                    (a1:(term#term)list)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type)) has_type
                    (tty:type))
               ==> (?(x:(char)list) (ty:type).
                        (p2:term) =
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type) /\
                        (p1:term) has_type (ty:type)) /\
                   (!(s:term) (s':term).
                        (MEM:term#term->(term#term)list->bool)
                        ((s':term),(s:term))
                        (a1:(term#term)list)
                        ==> (?(x:(char)list) (ty:type).
                                 (s:term) =
                                 (Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type) /\
                                 (s':term) has_type (ty:type)))
               ==> (if (p2:term) =
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type)
                    then (p1:term)
                    else (REV_ASSOCD:term->(term#term)list->term->term)
                         ((Var:(char)list->type->term) (x:(char)list)
                         (ty:type))
                         (a1:(term#term)list)
                         ((Var:(char)list->type->term) (x:(char)list)
                         (ty:type))) has_type
                   (tty:type)) [18]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_DISTINCT; term_INJ; LEFT_EXISTS_AND_THM]),17;
      !(p1:term) (p2:term) (a1:(term#term)list).
          ((!(s:term) (s':term).
                (MEM:term#term->(term#term)list->bool)
                ((s':term),(s:term))
                (a1:(term#term)list)
                ==> (?(x:(char)list) (ty:type).
                         (s:term) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type) /\
                         (s':term) has_type (ty:type)))
           ==> (REV_ASSOCD:term->(term#term)list->term->term)
               ((Var:(char)list->type->term) (x:(char)list) (ty:type))
               (a1:(term#term)list)
               ((Var:(char)list->type->term) (x:(char)list) (ty:type)) has_type
               (tty:type))
          ==> (?(x:(char)list) (ty:type).
                   (p2:term) =
                   (Var:(char)list->type->term) (x:(char)list)
                   (ty:type) /\
                   (p1:term) has_type (ty:type)) /\
              (!(s:term) (s':term).
                   (MEM:term#term->(term#term)list->bool)
                   ((s':term),(s:term))
                   (a1:(term#term)list)
                   ==> (?(x:(char)list) (ty:type).
                            (s:term) =
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type) /\
                            (s':term) has_type (ty:type)))
          ==> (if (p2:term) =
                  (Var:(char)list->type->term) (x:(char)list) (ty:type)
               then (p1:term)
               else (REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                    (a1:(term#term)list)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type))) has_type
              (tty:type) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [has_type_CASES]))),4,18;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,19;
    ~((Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
      (tty:type))
    ==> (!(p1:term) (p2:term) (a1:(term#term)list).
             ((Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
              (tty:type) /\
              (!(s:term) (s':term).
                   (MEM:term#term->(term#term)list->bool)
                   ((s':term),(s:term))
                   (a1:(term#term)list)
                   ==> (?(x:(char)list) (ty:type).
                            (s:term) =
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type) /\
                            (s':term) has_type (ty:type)))
              ==> (REV_ASSOCD:term->(term#term)list->term->term)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (a1:(term#term)list)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type)) has_type
                  (tty:type))
             ==> (Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
                 (tty:type) /\
                 (?(x:(char)list) (ty:type).
                      (p2:term) =
                      (Var:(char)list->type->term) (x:(char)list)
                      (ty:type) /\
                      (p1:term) has_type (ty:type)) /\
                 (!(s:term) (s':term).
                      (MEM:term#term->(term#term)list->bool)
                      ((s':term),(s:term))
                      (a1:(term#term)list)
                      ==> (?(x:(char)list) (ty:type).
                               (s:term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type) /\
                               (s':term) has_type (ty:type)))
             ==> (if (p2:term) =
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type)
                  then (p1:term)
                  else (REV_ASSOCD:term->(term#term)list->term->term)
                       ((Var:(char)list->type->term) (x:(char)list)
                       (ty:type))
                       (a1:(term#term)list)
                       ((Var:(char)list->type->term) (x:(char)list)
                       (ty:type))) has_type
                 (tty:type)) [20]
    proof
      assume ~((Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
               (tty:type)) [21];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),21;
    !(p1:term) (p2:term) (a1:(term#term)list).
        ((Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
         (tty:type) /\
         (!(s:term) (s':term).
              (MEM:term#term->(term#term)list->bool)
              ((s':term),(s:term))
              (a1:(term#term)list)
              ==> (?(x:(char)list) (ty:type).
                       (s:term) =
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type) /\
                       (s':term) has_type (ty:type)))
         ==> (REV_ASSOCD:term->(term#term)list->term->term)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (a1:(term#term)list)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type)) has_type
             (tty:type))
        ==> (Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
            (tty:type) /\
            (?(x:(char)list) (ty:type).
                 (p2:term) =
                 (Var:(char)list->type->term) (x:(char)list) (ty:type) /\
                 (p1:term) has_type (ty:type)) /\
            (!(s:term) (s':term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (a1:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type) /\
                          (s':term) has_type (ty:type)))
        ==> (if (p2:term) =
                (Var:(char)list->type->term) (x:(char)list) (ty:type)
             then (p1:term)
             else (REV_ASSOCD:term->(term#term)list->term->term)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (a1:(term#term)list)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))) has_type
            (tty:type) [22]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "(Var x ty) has_type tty")),3,20;
    !(p1:term) (p2:term) (a1:(term#term)list).
        ((Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
         (tty:type) /\
         (!(s:term) (s':term).
              (MEM:term#term->(term#term)list->bool)
              ((s':term),(s:term))
              (a1:(term#term)list)
              ==> (?(x:(char)list) (ty:type).
                       (s:term) =
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type) /\
                       (s':term) has_type (ty:type)))
         ==> (REV_ASSOCD:term->(term#term)list->term->term)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (a1:(term#term)list)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type)) has_type
             (tty:type))
        ==> (Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
            (tty:type) /\
            ((?(s:term) (s':term).
                  (s':term) = (p1:term) /\ (s:term) = (p2:term))
             ==> (?(x:(char)list) (ty:type).
                      (p2:term) =
                      (Var:(char)list->type->term) (x:(char)list)
                      (ty:type) /\
                      (p1:term) has_type (ty:type))) /\
            (!(s:term) (s':term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (a1:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type) /\
                          (s':term) has_type (ty:type)))
        ==> (if (p2:term) =
                (Var:(char)list->type->term) (x:(char)list) (ty:type)
             then (p1:term)
             else (REV_ASSOCD:term->(term#term)list->term->term)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (a1:(term#term)list)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))) has_type
            (tty:type) [23]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_EXISTS_AND_THM; EXISTS_REFL]),22;
    !(p1:term) (p2:term) (a1:(term#term)list).
        ((Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
         (tty:type) /\
         (!(s:term) (s':term).
              (MEM:term#term->(term#term)list->bool)
              ((s':term),(s:term))
              (a1:(term#term)list)
              ==> (?(x:(char)list) (ty:type).
                       (s:term) =
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type) /\
                       (s':term) has_type (ty:type)))
         ==> (REV_ASSOCD:term->(term#term)list->term->term)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (a1:(term#term)list)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type)) has_type
             (tty:type))
        ==> (Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
            (tty:type) /\
            (!(s:term) (s':term).
                 ((s':term),(s:term) = (p1:term),(p2:term)
                  ==> (?(x:(char)list) (ty:type).
                           (s:term) =
                           (Var:(char)list->type->term) (x:(char)list)
                           (ty:type) /\
                           (s':term) has_type (ty:type))) /\
                 ((MEM:term#term->(term#term)list->bool)
                  ((s':term),(s:term))
                  (a1:(term#term)list)
                  ==> (?(x:(char)list) (ty:type).
                           (s:term) =
                           (Var:(char)list->type->term) (x:(char)list)
                           (ty:type) /\
                           (s':term) has_type (ty:type))))
        ==> (if (p2:term) =
                (Var:(char)list->type->term) (x:(char)list) (ty:type)
             then (p1:term)
             else (REV_ASSOCD:term->(term#term)list->term->term)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (a1:(term#term)list)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))) has_type
            (tty:type) [24]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FORALL_AND_THM; LEFT_FORALL_IMP_THM; PAIR_EQ]),23;
    !(p1:term) (p2:term) (a1:(term#term)list).
        ((Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
         (tty:type) /\
         (!(s:term) (s':term).
              (MEM:term#term->(term#term)list->bool)
              ((s':term),(s:term))
              (a1:(term#term)list)
              ==> (?(x:(char)list) (ty:type).
                       (s:term) =
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type) /\
                       (s':term) has_type (ty:type)))
         ==> (REV_ASSOCD:term->(term#term)list->term->term)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (a1:(term#term)list)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type)) has_type
             (tty:type))
        ==> (Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
            (tty:type) /\
            (!(s:term) (s':term).
                 (s':term),(s:term) = (p1:term),(p2:term) \/
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (a1:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type) /\
                          (s':term) has_type (ty:type)))
        ==> (if (p2:term) =
                (Var:(char)list->type->term) (x:(char)list) (ty:type)
             then (p1:term)
             else (REV_ASSOCD:term->(term#term)list->term->term)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (a1:(term#term)list)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))) has_type
            (tty:type) [25]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "a \\/ b ==> c <=> (a ==> c) /\\ (b ==> c)")]),24;
    ((Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
     (tty:type) /\
     (!(s:term) (s':term).
          (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
          []
          ==> (?(x:(char)list) (ty:type).
                   (s:term) =
                   (Var:(char)list->type->term) (x:(char)list)
                   (ty:type) /\
                   (s':term) has_type (ty:type)))
     ==> (REV_ASSOCD:term->(term#term)list->term->term)
         ((Var:(char)list->type->term) (x:(char)list) (ty:type))
         []
         ((Var:(char)list->type->term) (x:(char)list) (ty:type)) has_type
         (tty:type)) /\
    (!(a0:term#term) (a1:(term#term)list).
         ((Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
          (tty:type) /\
          (!(s:term) (s':term).
               (MEM:term#term->(term#term)list->bool)
               ((s':term),(s:term))
               (a1:(term#term)list)
               ==> (?(x:(char)list) (ty:type).
                        (s:term) =
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type) /\
                        (s':term) has_type (ty:type)))
          ==> (REV_ASSOCD:term->(term#term)list->term->term)
              ((Var:(char)list->type->term) (x:(char)list) (ty:type))
              (a1:(term#term)list)
              ((Var:(char)list->type->term) (x:(char)list) (ty:type)) has_type
              (tty:type))
         ==> (Var:(char)list->type->term) (x:(char)list) (ty:type) has_type
             (tty:type) /\
             (!(s:term) (s':term).
                  (MEM:term#term->(term#term)list->bool)
                  ((s':term),(s:term))
                  ((CONS:term#term->(term#term)list->(term#term)list)
                   (a0:term#term)
                  (a1:(term#term)list))
                  ==> (?(x:(char)list) (ty:type).
                           (s:term) =
                           (Var:(char)list->type->term) (x:(char)list)
                           (ty:type) /\
                           (s':term) has_type (ty:type)))
         ==> (REV_ASSOCD:term->(term#term)list->term->term)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             ((CONS:term#term->(term#term)list->(term#term)list)
              (a0:term#term)
             (a1:(term#term)list))
             ((Var:(char)list->type->term) (x:(char)list) (ty:type)) has_type
             (tty:type)) [26]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REV_ASSOCD; MEM; FORALL_PAIR_THM]),25;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC list_INDUCT),26;
  !(a0:(char)list) (a1:type) (ty:type) (ilist:(term#term)list).
      (Var:(char)list->type->term) (a0:(char)list) (a1:type) has_type
      (ty:type) /\
      (!(s:term) (s':term).
           (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
           (ilist:(term#term)list)
           ==> (?(x:(char)list) (ty:type).
                    (s:term) =
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type) /\
                    (s':term) has_type (ty:type)))
      ==> (REV_ASSOCD:term->(term#term)list->term->term)
          ((Var:(char)list->type->term) (a0:(char)list) (a1:type))
          (ilist:(term#term)list)
          ((Var:(char)list->type->term) (a0:(char)list) (a1:type)) has_type
          (ty:type) [27]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x:string"; parse_term "ty:type"; parse_term "tty:type"]),2;
  !(a:type) (ty:type) (ilist:(term#term)list).
      (Equal:type->term) (a:type) has_type (ty:type) /\
      (!(s:term) (s':term).
           (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
           (ilist:(term#term)list)
           ==> (?(x:(char)list) (ty:type).
                    (s:term) =
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type) /\
                    (s':term) has_type (ty:type)))
      ==> (Equal:type->term) (a:type) has_type (ty:type) [28]
    from SIMP_TAC [];
  !(a:type) (ty:type) (ilist:(term#term)list).
      (Select:type->term) (a:type) has_type (ty:type) /\
      (!(s:term) (s':term).
           (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
           (ilist:(term#term)list)
           ==> (?(x:(char)list) (ty:type).
                    (s:term) =
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type) /\
                    (s':term) has_type (ty:type)))
      ==> (Select:type->term) (a:type) has_type (ty:type) [29]
    from SIMP_TAC [];
  !(s:term) (t:term).
      (!(ty:type) (ilist:(term#term)list).
           (s:term) has_type (ty:type) /\
           (!(s:term) (s':term).
                (MEM:term#term->(term#term)list->bool)
                ((s':term),(s:term))
                (ilist:(term#term)list)
                ==> (?(x:(char)list) (ty:type).
                         (s:term) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type) /\
                         (s':term) has_type (ty:type)))
           ==> (VSUBST:(term#term)list->term->term)
               (ilist:(term#term)list)
               (s:term) has_type
               (ty:type)) /\
      (!(ty:type) (ilist:(term#term)list).
           (t:term) has_type (ty:type) /\
           (!(s:term) (s':term).
                (MEM:term#term->(term#term)list->bool)
                ((s':term),(s:term))
                (ilist:(term#term)list)
                ==> (?(x:(char)list) (ty:type).
                         (s:term) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type) /\
                         (s':term) has_type (ty:type)))
           ==> (VSUBST:(term#term)list->term->term)
               (ilist:(term#term)list)
               (t:term) has_type
               (ty:type))
      ==> (!(ty:type) (ilist:(term#term)list).
               (Comb:term->term->term) (s:term) (t:term) has_type
               (ty:type) /\
               (!(s:term) (s':term).
                    (MEM:term#term->(term#term)list->bool)
                    ((s':term),(s:term))
                    (ilist:(term#term)list)
                    ==> (?(x:(char)list) (ty:type).
                             (s:term) =
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type) /\
                             (s':term) has_type (ty:type)))
               ==> (Comb:term->term->term)
                   ((VSUBST:(term#term)list->term->term)
                    (ilist:(term#term)list)
                   (s:term))
                   ((VSUBST:(term#term)list->term->term)
                    (ilist:(term#term)list)
                   (t:term)) has_type
                   (ty:type)) [30]
  proof
    let s t be term;
    !(ilist:(term#term)list) (ty:type).
        (!(s:term) (s':term).
             (MEM:term#term->(term#term)list->bool)
             ((s':term),(s:term))
             (ilist:(term#term)list)
             ==> (?(x:(char)list) (ty:type).
                      (s:term) =
                      (Var:(char)list->type->term) (x:(char)list)
                      (ty:type) /\
                      (s':term) has_type (ty:type)))
        ==> (Comb:term->term->term) (s:term) (t:term) has_type
            (ty:type)
        ==> (!(ty:type) (ilist:(term#term)list).
                 (t:term) has_type (ty:type) /\
                 (!(s:term) (s':term).
                      (MEM:term#term->(term#term)list->bool)
                      ((s':term),(s:term))
                      (ilist:(term#term)list)
                      ==> (?(x:(char)list) (ty:type).
                               (s:term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type) /\
                               (s':term) has_type (ty:type)))
                 ==> (VSUBST:(term#term)list->term->term)
                     (ilist:(term#term)list)
                     (t:term) has_type
                     (ty:type))
        ==> (!(ty:type) (ilist:(term#term)list).
                 (s:term) has_type (ty:type) /\
                 (!(s:term) (s':term).
                      (MEM:term#term->(term#term)list->bool)
                      ((s':term),(s:term))
                      (ilist:(term#term)list)
                      ==> (?(x:(char)list) (ty:type).
                               (s:term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type) /\
                               (s':term) has_type (ty:type)))
                 ==> (VSUBST:(term#term)list->term->term)
                     (ilist:(term#term)list)
                     (s:term) has_type
                     (ty:type))
        ==> (Comb:term->term->term)
            ((VSUBST:(term#term)list->term->term)
             (ilist:(term#term)list)
            (s:term))
            ((VSUBST:(term#term)list->term->term)
             (ilist:(term#term)list)
            (t:term)) has_type
            (ty:type) [31]
    proof
      let ilist be (term#term)list;
      let ty be type;
      assume !(s:term) (s':term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (ilist:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type) /\
                          (s':term) has_type (ty:type)) [32];
      assume (Comb:term->term->term) (s:term) (t:term) has_type
             (ty:type) [33];
      assume !(ty:type) (ilist:(term#term)list).
                 (t:term) has_type (ty:type) /\
                 (!(s:term) (s':term).
                      (MEM:term#term->(term#term)list->bool)
                      ((s':term),(s:term))
                      (ilist:(term#term)list)
                      ==> (?(x:(char)list) (ty:type).
                               (s:term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type) /\
                               (s':term) has_type (ty:type)))
                 ==> (VSUBST:(term#term)list->term->term)
                     (ilist:(term#term)list)
                     (t:term) has_type
                     (ty:type) [34];
      assume !(ty:type) (ilist:(term#term)list).
                 (s:term) has_type (ty:type) /\
                 (!(s:term) (s':term).
                      (MEM:term#term->(term#term)list->bool)
                      ((s':term),(s:term))
                      (ilist:(term#term)list)
                      ==> (?(x:(char)list) (ty:type).
                               (s:term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type) /\
                               (s':term) has_type (ty:type)))
                 ==> (VSUBST:(term#term)list->term->term)
                     (ilist:(term#term)list)
                     (s:term) has_type
                     (ty:type) [35];
      !(dty:type).
          (t:term) has_type (dty:type)
          ==> (s:term) has_type
              (Fun:type->type->type) (dty:type) (ty:type)
          ==> (Comb:term->term->term)
              ((VSUBST:(term#term)list->term->term)
               (ilist:(term#term)list)
              (s:term))
              ((VSUBST:(term#term)list->term->term)
               (ilist:(term#term)list)
              (t:term)) has_type
              (ty:type) [36]
      proof
        let dty be type;
        assume (t:term) has_type (dty:type) [37];
        assume (s:term) has_type
               (Fun:type->type->type) (dty:type) (ty:type) [38];
        (s:term) has_type (Fun:type->type->type) (dty:type) (ty:type) /\
        (!(s:term) (s':term).
             (MEM:term#term->(term#term)list->bool)
             ((s':term),(s:term))
             (ilist:(term#term)list)
             ==> (?(x:(char)list) (ty:type).
                      (s:term) =
                      (Var:(char)list->type->term) (x:(char)list)
                      (ty:type) /\
                      (s':term) has_type (ty:type))) [39]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),34,33,32,38,37;
        (VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
        (s:term) has_type
        (Fun:type->type->type) (dty:type) (ty:type) [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),35,34,33,32,38,37,39;
        (t:term) has_type (dty:type) /\
        (!(s:term) (s':term).
             (MEM:term#term->(term#term)list->bool)
             ((s':term),(s:term))
             (ilist:(term#term)list)
             ==> (?(x:(char)list) (ty:type).
                      (s:term) =
                      (Var:(char)list->type->term) (x:(char)list)
                      (ty:type) /\
                      (s':term) has_type (ty:type))) [41]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),35,33,32,38,37;
        (VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
        (t:term) has_type
        (dty:type) [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),35,34,33,32,38,37,41;
        (VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
        (s:term) has_type
        (Fun:type->type->type) (dty:type) (ty:type) /\
        (VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
        (t:term) has_type
        (dty:type) [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),35,34,33,32,38,37,40,42;
        ?(dty:type).
            (VSUBST:(term#term)list->term->term)
            (ilist:(term#term)list)
            (s:term) has_type
            (Fun:type->type->type) (dty:type) (ty:type) /\
            (VSUBST:(term#term)list->term->term)
            (ilist:(term#term)list)
            (t:term) has_type
            (dty:type) [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "dty:type")),35,34,33,32,38,37,43;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (el 3 (CONJUNCTS has_type_RULES))),35,34,33,32,38,37,44;
      (?(dty:type).
           (s:term) has_type
           (Fun:type->type->type) (dty:type) (ty:type) /\
           (t:term) has_type (dty:type))
      ==> (Comb:term->term->term)
          ((VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
          (s:term))
          ((VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
          (t:term)) has_type
          (ty:type) [45]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "dty:type") STRIP_ASSUME_TAC)),35,34,33,32,36;
      (?(s':term) (t':term) (dty:type).
           (s:term) = (s':term) /\
           (t:term) = (t':term) /\
           (s':term) has_type
           (Fun:type->type->type) (dty:type) (ty:type) /\
           (t':term) has_type (dty:type))
      ==> (Comb:term->term->term)
          ((VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
          (s:term))
          ((VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
          (t:term)) has_type
          (ty:type) [46]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),35,34,33,32,45;
      (?(n:(char)list).
           (Comb:term->term->term) (s:term) (t:term) =
           (Var:(char)list->type->term) (n:(char)list) (ty:type)) \/
      (?(ty':type).
           (Comb:term->term->term) (s:term) (t:term) =
           (Equal:type->term) (ty':type) /\
           (ty:type) =
           (Fun:type->type->type) (ty':type)
           ((Fun:type->type->type) (ty':type) (Bool:type))) \/
      (?(ty':type).
           (Comb:term->term->term) (s:term) (t:term) =
           (Select:type->term) (ty':type) /\
           (ty:type) =
           (Fun:type->type->type)
           ((Fun:type->type->type) (ty':type) (Bool:type))
           (ty':type)) \/
      (?(s':term) (t':term) (dty:type).
           (Comb:term->term->term) (s:term) (t:term) =
           (Comb:term->term->term) (s':term) (t':term) /\
           (s':term) has_type
           (Fun:type->type->type) (dty:type) (ty:type) /\
           (t':term) has_type (dty:type)) \/
      (?(n:(char)list) (dty:type) (t':term) (rty:type).
           (Comb:term->term->term) (s:term) (t:term) =
           (Abs:(char)list->type->term->term) (n:(char)list) (dty:type)
           (t':term) /\
           (ty:type) = (Fun:type->type->type) (dty:type) (rty:type) /\
           (t':term) has_type (rty:type))
      ==> (Comb:term->term->term)
          ((VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
          (s:term))
          ((VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
          (t:term)) has_type
          (ty:type) [47]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [term_DISTINCT; term_INJ; GSYM CONJ_ASSOC]),35,34,33,32,46;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [has_type_CASES]))),35,34,33,32,47;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),31;
  !(a0:term) (a1:term).
      (!(ty:type) (ilist:(term#term)list).
           (a0:term) has_type (ty:type) /\
           (!(s:term) (s':term).
                (MEM:term#term->(term#term)list->bool)
                ((s':term),(s:term))
                (ilist:(term#term)list)
                ==> (?(x:(char)list) (ty:type).
                         (s:term) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type) /\
                         (s':term) has_type (ty:type)))
           ==> (VSUBST:(term#term)list->term->term)
               (ilist:(term#term)list)
               (a0:term) has_type
               (ty:type)) /\
      (!(ty:type) (ilist:(term#term)list).
           (a1:term) has_type (ty:type) /\
           (!(s:term) (s':term).
                (MEM:term#term->(term#term)list->bool)
                ((s':term),(s:term))
                (ilist:(term#term)list)
                ==> (?(x:(char)list) (ty:type).
                         (s:term) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type) /\
                         (s':term) has_type (ty:type)))
           ==> (VSUBST:(term#term)list->term->term)
               (ilist:(term#term)list)
               (a1:term) has_type
               (ty:type))
      ==> (!(ty:type) (ilist:(term#term)list).
               (Comb:term->term->term) (a0:term) (a1:term) has_type
               (ty:type) /\
               (!(s:term) (s':term).
                    (MEM:term#term->(term#term)list->bool)
                    ((s':term),(s:term))
                    (ilist:(term#term)list)
                    ==> (?(x:(char)list) (ty:type).
                             (s:term) =
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type) /\
                             (s':term) has_type (ty:type)))
               ==> (Comb:term->term->term)
                   ((VSUBST:(term#term)list->term->term)
                    (ilist:(term#term)list)
                   (a0:term))
                   ((VSUBST:(term#term)list->term->term)
                    (ilist:(term#term)list)
                   (a1:term)) has_type
                   (ty:type)) [48]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "s:term"; parse_term "t:term"]),30;
  !(t:term) (x:(char)list) (ty:type).
      (!(ty:type) (ilist:(term#term)list).
           (t:term) has_type (ty:type) /\
           (!(s:term) (s':term).
                (MEM:term#term->(term#term)list->bool)
                ((s':term),(s:term))
                (ilist:(term#term)list)
                ==> (?(x:(char)list) (ty:type).
                         (s:term) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type) /\
                         (s':term) has_type (ty:type)))
           ==> (VSUBST:(term#term)list->term->term)
               (ilist:(term#term)list)
               (t:term) has_type
               (ty:type))
      ==> (!(ty':type) (ilist:(term#term)list).
               (Abs:(char)list->type->term->term) (x:(char)list)
               (ty:type)
               (t:term) has_type
               (ty':type) /\
               (!(s:term) (s':term).
                    (MEM:term#term->(term#term)list->bool)
                    ((s':term),(s:term))
                    (ilist:(term#term)list)
                    ==> (?(x:(char)list) (ty:type).
                             (s:term) =
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type) /\
                             (s':term) has_type (ty:type)))
               ==> (let (ilist':(term#term)list) =
                        (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                        (\((s':term),(s:term)).
                             ~((s:term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type)))
                        (ilist:(term#term)list) in
                    let (t':term) =
                        (VSUBST:(term#term)list->term->term)
                        (ilist':(term#term)list)
                        (t:term) in
                    if (EX:(term#term->bool)->(term#term)list->bool)
                       (\((s':term),(s:term)).
                            (VFREE_IN:term->term->bool)
                            ((Var:(char)list->type->term)
                             (x:(char)list)
                            (ty:type))
                            (s':term) /\
                            (VFREE_IN:term->term->bool) (s:term)
                            (t:term))
                       (ilist':(term#term)list)
                    then let (z:(char)list) =
                             (VARIANT:term->(char)list->type->(char)list)
                             (t':term)
                             (x:(char)list)
                             (ty:type) in
                         let (ilist'':(term#term)list) =
                             (CONS:term#term->(term#term)list->(term#term)list)
                             ((Var:(char)list->type->term)
                              (z:(char)list)
                              (ty:type),
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type))
                             (ilist':(term#term)list) in
                         (Abs:(char)list->type->term->term)
                         (z:(char)list)
                         (ty:type)
                         ((VSUBST:(term#term)list->term->term)
                          (ilist'':(term#term)list)
                         (t:term))
                    else (Abs:(char)list->type->term->term)
                         (x:(char)list)
                         (ty:type)
                         (t':term)) has_type
                   (ty':type)) [49]
  proof
    let t be term;
    let x be (char)list;
    let ty be type;
    (!(ty:type) (ilist:(term#term)list).
         (t:term) has_type (ty:type) /\
         (!(s:term) (s':term).
              (MEM:term#term->(term#term)list->bool)
              ((s':term),(s:term))
              (ilist:(term#term)list)
              ==> (?(x:(char)list) (ty:type).
                       (s:term) =
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type) /\
                       (s':term) has_type (ty:type)))
         ==> (VSUBST:(term#term)list->term->term)
             (ilist:(term#term)list)
             (t:term) has_type
             (ty:type))
    ==> (!(ty':type) (ilist:(term#term)list).
             (Abs:(char)list->type->term->term) (x:(char)list)
             (ty:type)
             (t:term) has_type
             (ty':type) /\
             (!(s:term) (s':term).
                  (MEM:term#term->(term#term)list->bool)
                  ((s':term),(s:term))
                  (ilist:(term#term)list)
                  ==> (?(x:(char)list) (ty:type).
                           (s:term) =
                           (Var:(char)list->type->term) (x:(char)list)
                           (ty:type) /\
                           (s':term) has_type (ty:type)))
             ==> (let (ilist':(term#term)list) =
                      (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                      (\((s':term),(s:term)).
                           ~((s:term) =
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type)))
                      (ilist:(term#term)list) in
                  let (t':term) =
                      (VSUBST:(term#term)list->term->term)
                      (ilist':(term#term)list)
                      (t:term) in
                  if (EX:(term#term->bool)->(term#term)list->bool)
                     (\((s':term),(s:term)).
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (x:(char)list)
                          (ty:type))
                          (s':term) /\
                          (VFREE_IN:term->term->bool) (s:term) (t:term))
                     (ilist':(term#term)list)
                  then let (z:(char)list) =
                           (VARIANT:term->(char)list->type->(char)list)
                           (t':term)
                           (x:(char)list)
                           (ty:type) in
                       let (ilist'':(term#term)list) =
                           (CONS:term#term->(term#term)list->(term#term)list)
                           ((Var:(char)list->type->term) (z:(char)list)
                            (ty:type),
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type))
                           (ilist':(term#term)list) in
                       (Abs:(char)list->type->term->term)
                       (z:(char)list)
                       (ty:type)
                       ((VSUBST:(term#term)list->term->term)
                        (ilist'':(term#term)list)
                       (t:term))
                  else (Abs:(char)list->type->term->term)
                       (x:(char)list)
                       (ty:type)
                       (t':term)) has_type
                 (ty':type)) [50]
    proof
      assume !(ty:type) (ilist:(term#term)list).
                 (t:term) has_type (ty:type) /\
                 (!(s:term) (s':term).
                      (MEM:term#term->(term#term)list->bool)
                      ((s':term),(s:term))
                      (ilist:(term#term)list)
                      ==> (?(x:(char)list) (ty:type).
                               (s:term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type) /\
                               (s':term) has_type (ty:type)))
                 ==> (VSUBST:(term#term)list->term->term)
                     (ilist:(term#term)list)
                     (t:term) has_type
                     (ty:type) [51];
      !(ilist:(term#term)list) (fty:type).
          (Abs:(char)list->type->term->term) (x:(char)list) (ty:type)
          (t:term) has_type
          (fty:type) /\
          (!(s:term) (s':term).
               (MEM:term#term->(term#term)list->bool)
               ((s':term),(s:term))
               (ilist:(term#term)list)
               ==> (?(x:(char)list) (ty:type).
                        (s:term) =
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type) /\
                        (s':term) has_type (ty:type)))
          ==> (let (ilist':(term#term)list) =
                   (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                   (\((s':term),(s:term)).
                        ~((s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)))
                   (ilist:(term#term)list) in
               let (t':term) =
                   (VSUBST:(term#term)list->term->term)
                   (ilist':(term#term)list)
                   (t:term) in
               if (EX:(term#term->bool)->(term#term)list->bool)
                  (\((s':term),(s:term)).
                       (VFREE_IN:term->term->bool)
                       ((Var:(char)list->type->term) (x:(char)list)
                       (ty:type))
                       (s':term) /\
                       (VFREE_IN:term->term->bool) (s:term) (t:term))
                  (ilist':(term#term)list)
               then let (z:(char)list) =
                        (VARIANT:term->(char)list->type->(char)list)
                        (t':term)
                        (x:(char)list)
                        (ty:type) in
                    let (ilist'':(term#term)list) =
                        (CONS:term#term->(term#term)list->(term#term)list)
                        ((Var:(char)list->type->term) (z:(char)list)
                         (ty:type),
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type))
                        (ilist':(term#term)list) in
                    (Abs:(char)list->type->term->term) (z:(char)list)
                    (ty:type)
                    ((VSUBST:(term#term)list->term->term)
                     (ilist'':(term#term)list)
                    (t:term))
               else (Abs:(char)list->type->term->term) (x:(char)list)
                    (ty:type)
                    (t':term)) has_type
              (fty:type) [52]
      proof
        let ilist be (term#term)list;
        let fty be type;
        (!(s:term) (s':term).
             (MEM:term#term->(term#term)list->bool)
             ((s':term),(s:term))
             (ilist:(term#term)list)
             ==> (?(x:(char)list) (ty:type).
                      (s:term) =
                      (Var:(char)list->type->term) (x:(char)list)
                      (ty:type) /\
                      (s':term) has_type (ty:type)))
        ==> (Abs:(char)list->type->term->term) (x:(char)list) (ty:type)
            (t:term) has_type
            (fty:type)
        ==> (let (ilist':(term#term)list) =
                 (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                 (\((s':term),(s:term)).
                      ~((s:term) =
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type)))
                 (ilist:(term#term)list) in
             let (t':term) =
                 (VSUBST:(term#term)list->term->term)
                 (ilist':(term#term)list)
                 (t:term) in
             if (EX:(term#term->bool)->(term#term)list->bool)
                (\((s':term),(s:term)).
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (x:(char)list)
                     (ty:type))
                     (s':term) /\
                     (VFREE_IN:term->term->bool) (s:term) (t:term))
                (ilist':(term#term)list)
             then let (z:(char)list) =
                      (VARIANT:term->(char)list->type->(char)list)
                      (t':term)
                      (x:(char)list)
                      (ty:type) in
                  let (ilist'':(term#term)list) =
                      (CONS:term#term->(term#term)list->(term#term)list)
                      ((Var:(char)list->type->term) (z:(char)list)
                       (ty:type),
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type))
                      (ilist':(term#term)list) in
                  (Abs:(char)list->type->term->term) (z:(char)list)
                  (ty:type)
                  ((VSUBST:(term#term)list->term->term)
                   (ilist'':(term#term)list)
                  (t:term))
             else (Abs:(char)list->type->term->term) (x:(char)list)
                  (ty:type)
                  (t':term)) has_type
            (fty:type) [53]
        proof
          assume !(s:term) (s':term).
                     (MEM:term#term->(term#term)list->bool)
                     ((s':term),(s:term))
                     (ilist:(term#term)list)
                     ==> (?(x:(char)list) (ty:type).
                              (s:term) =
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type) /\
                              (s':term) has_type (ty:type)) [54];
          assume (Abs:(char)list->type->term->term) (x:(char)list)
                 (ty:type)
                 (t:term) has_type
                 (fty:type) [55];
          !(ilist':(term#term)list).
              (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
              (\((s':term),(s:term)).
                   ~((s:term) =
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type)))
              (ilist:(term#term)list) =
              (ilist':(term#term)list)
              ==> (let (t':term) =
                       (VSUBST:(term#term)list->term->term)
                       (ilist':(term#term)list)
                       (t:term) in
                   if (EX:(term#term->bool)->(term#term)list->bool)
                      (\((s':term),(s:term)).
                           (VFREE_IN:term->term->bool)
                           ((Var:(char)list->type->term) (x:(char)list)
                           (ty:type))
                           (s':term) /\
                           (VFREE_IN:term->term->bool) (s:term)
                           (t:term))
                      (ilist':(term#term)list)
                   then let (z:(char)list) =
                            (VARIANT:term->(char)list->type->(char)list)
                            (t':term)
                            (x:(char)list)
                            (ty:type) in
                        let (ilist'':(term#term)list) =
                            (CONS:term#term->(term#term)list->(term#term)list)
                            ((Var:(char)list->type->term)
                             (z:(char)list)
                             (ty:type),
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type))
                            (ilist':(term#term)list) in
                        (Abs:(char)list->type->term->term)
                        (z:(char)list)
                        (ty:type)
                        ((VSUBST:(term#term)list->term->term)
                         (ilist'':(term#term)list)
                        (t:term))
                   else (Abs:(char)list->type->term->term)
                        (x:(char)list)
                        (ty:type)
                        (t':term)) has_type
                  (fty:type) [56]
          proof
            let ilist' be (term#term)list;
            assume (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                   (\((s':term),(s:term)).
                        ~((s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)))
                   (ilist:(term#term)list) =
                   (ilist':(term#term)list) [57];
            !(t':term).
                (VSUBST:(term#term)list->term->term)
                (ilist':(term#term)list)
                (t:term) =
                (t':term)
                ==> (if (EX:(term#term->bool)->(term#term)list->bool)
                        (\((s':term),(s:term)).
                             (VFREE_IN:term->term->bool)
                             ((Var:(char)list->type->term)
                              (x:(char)list)
                             (ty:type))
                             (s':term) /\
                             (VFREE_IN:term->term->bool) (s:term)
                             (t:term))
                        (ilist':(term#term)list)
                     then let (z:(char)list) =
                              (VARIANT:term->(char)list->type->(char)list)
                              (t':term)
                              (x:(char)list)
                              (ty:type) in
                          let (ilist'':(term#term)list) =
                              (CONS:term#term->(term#term)list->(term#term)list)
                              ((Var:(char)list->type->term)
                               (z:(char)list)
                               (ty:type),
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type))
                              (ilist':(term#term)list) in
                          (Abs:(char)list->type->term->term)
                          (z:(char)list)
                          (ty:type)
                          ((VSUBST:(term#term)list->term->term)
                           (ilist'':(term#term)list)
                          (t:term))
                     else (Abs:(char)list->type->term->term)
                          (x:(char)list)
                          (ty:type)
                          (t':term)) has_type
                    (fty:type) [58]
            proof
              let t' be term;
              assume (VSUBST:(term#term)list->term->term)
                     (ilist':(term#term)list)
                     (t:term) =
                     (t':term) [59];
              !(rty:type).
                  (fty:type) =
                  (Fun:type->type->type) (ty:type) (rty:type) /\
                  (t:term) has_type (rty:type)
                  ==> (if (EX:(term#term->bool)->(term#term)list->bool)
                          (\((s':term),(s:term)).
                               (VFREE_IN:term->term->bool)
                               ((Var:(char)list->type->term)
                                (x:(char)list)
                               (ty:type))
                               (s':term) /\
                               (VFREE_IN:term->term->bool) (s:term)
                               (t:term))
                          (ilist':(term#term)list)
                       then let (z:(char)list) =
                                (VARIANT:term->(char)list->type->(char)list)
                                (t':term)
                                (x:(char)list)
                                (ty:type) in
                            let (ilist'':(term#term)list) =
                                (CONS:term#term->(term#term)list->(term#term)list)
                                ((Var:(char)list->type->term)
                                 (z:(char)list)
                                 (ty:type),
                                 (Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type))
                                (ilist':(term#term)list) in
                            (Abs:(char)list->type->term->term)
                            (z:(char)list)
                            (ty:type)
                            ((VSUBST:(term#term)list->term->term)
                             (ilist'':(term#term)list)
                            (t:term))
                       else (Abs:(char)list->type->term->term)
                            (x:(char)list)
                            (ty:type)
                            (t':term)) has_type
                      (fty:type) [60]
              proof
                let rty be type;
                (t:term) has_type (rty:type)
                ==> (if (EX:(term#term->bool)->(term#term)list->bool)
                        (\((s':term),(s:term)).
                             (VFREE_IN:term->term->bool)
                             ((Var:(char)list->type->term)
                              (x:(char)list)
                             (ty:type))
                             (s':term) /\
                             (VFREE_IN:term->term->bool) (s:term)
                             (t:term))
                        (ilist':(term#term)list)
                     then let (z:(char)list) =
                              (VARIANT:term->(char)list->type->(char)list)
                              (t':term)
                              (x:(char)list)
                              (ty:type) in
                          let (ilist'':(term#term)list) =
                              (CONS:term#term->(term#term)list->(term#term)list)
                              ((Var:(char)list->type->term)
                               (z:(char)list)
                               (ty:type),
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type))
                              (ilist':(term#term)list) in
                          (Abs:(char)list->type->term->term)
                          (z:(char)list)
                          (ty:type)
                          ((VSUBST:(term#term)list->term->term)
                           (ilist'':(term#term)list)
                          (t:term))
                     else (Abs:(char)list->type->term->term)
                          (x:(char)list)
                          (ty:type)
                          (t':term)) has_type
                    (Fun:type->type->type) (ty:type) (rty:type) [61]
                proof
                  assume (t:term) has_type (rty:type) [62];
                  (EX:(term#term->bool)->(term#term)list->bool)
                  (\((s':term),(s:term)).
                       (VFREE_IN:term->term->bool)
                       ((Var:(char)list->type->term) (x:(char)list)
                       (ty:type))
                       (s':term) /\
                       (VFREE_IN:term->term->bool) (s:term) (t:term))
                  (ilist':(term#term)list)
                  ==> (let (z:(char)list) =
                           (VARIANT:term->(char)list->type->(char)list)
                           (t':term)
                           (x:(char)list)
                           (ty:type) in
                       let (ilist'':(term#term)list) =
                           (CONS:term#term->(term#term)list->(term#term)list)
                           ((Var:(char)list->type->term) (z:(char)list)
                            (ty:type),
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type))
                           (ilist':(term#term)list) in
                       (Abs:(char)list->type->term->term)
                       (z:(char)list)
                       (ty:type)
                       ((VSUBST:(term#term)list->term->term)
                        (ilist'':(term#term)list)
                       (t:term))) has_type
                      (Fun:type->type->type) (ty:type) (rty:type) [63]
                  proof
                    assume (EX:(term#term->bool)->(term#term)list->bool)
                           (\((s':term),(s:term)).
                              (VFREE_IN:term->term->bool)
                              ((Var:(char)list->type->term)
                               (x:(char)list)
                              (ty:type))
                              (s':term) /\
                              (VFREE_IN:term->term->bool) (s:term)
                              (t:term))
                           (ilist':(term#term)list) [64];
                    !(z:(char)list) (ilist'':(term#term)list).
                        (CONS:term#term->(term#term)list->(term#term)list)
                        ((Var:(char)list->type->term) (z:(char)list)
                         (ty:type),
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type))
                        (ilist':(term#term)list) =
                        (ilist'':(term#term)list)
                        ==> (VARIANT:term->(char)list->type->(char)list)
                            (t':term)
                            (x:(char)list)
                            (ty:type) =
                            (z:(char)list)
                        ==> (Abs:(char)list->type->term->term)
                            (z:(char)list)
                            (ty:type)
                            ((VSUBST:(term#term)list->term->term)
                             (ilist'':(term#term)list)
                            (t:term)) has_type
                            (Fun:type->type->type) (ty:type) (rty:type) [65]
                    proof
                      let z be (char)list;
                      let ilist'' be (term#term)list;
                      assume (CONS:term#term->(term#term)list->(term#term)list)
                             ((Var:(char)list->type->term)
                              (z:(char)list)
                              (ty:type),
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type))
                             (ilist':(term#term)list) =
                             (ilist'':(term#term)list) [66];
                      assume (VARIANT:term->(char)list->type->(char)list)
                             (t':term)
                             (x:(char)list)
                             (ty:type) =
                             (z:(char)list) [67];
                      !(s:term) (s':term).
                          (s':term) =
                          (Var:(char)list->type->term) (z:(char)list)
                          (ty:type) /\
                          (s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type) \/
                          ~((s:term) =
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type)) /\
                          (MEM:term#term->(term#term)list->bool)
                          ((s':term),(s:term))
                          (ilist:(term#term)list)
                          ==> (?(x:(char)list) (ty:type).
                                   (s:term) =
                                   (Var:(char)list->type->term)
                                   (x:(char)list)
                                   (ty:type) /\
                                   (s':term) has_type (ty:type)) [68]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [has_type_RULES]),54,57,59,62,64,67,66;
                      !(s:term) (s':term).
                          (s':term),(s:term) =
                          (Var:(char)list->type->term) (z:(char)list)
                          (ty:type),
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type) \/
                          ~((s:term) =
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type)) /\
                          (MEM:term#term->(term#term)list->bool)
                          ((s':term),(s:term))
                          (ilist:(term#term)list)
                          ==> (?(x:(char)list) (ty:type).
                                   (s:term) =
                                   (Var:(char)list->type->term)
                                   (x:(char)list)
                                   (ty:type) /\
                                   (s':term) has_type (ty:type)) [69]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),54,57,59,62,64,67,66,68;
                      !(s:term) (s':term).
                          (MEM:term#term->(term#term)list->bool)
                          ((s':term),(s:term))
                          ((CONS:term#term->(term#term)list->(term#term)list)
                           ((Var:(char)list->type->term) (z:(char)list)
                            (ty:type),
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type))
                          ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                           (\((s':term),(s:term)).
                                ~((s:term) =
                                  (Var:(char)list->type->term)
                                  (x:(char)list)
                                  (ty:type)))
                          (ilist:(term#term)list)))
                          ==> (?(x:(char)list) (ty:type).
                                   (s:term) =
                                   (Var:(char)list->type->term)
                                   (x:(char)list)
                                   (ty:type) /\
                                   (s':term) has_type (ty:type)) [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MEM; MEM_FILTER]),54,57,59,62,64,67,66,69;
                      !(s:term) (s':term).
                          (MEM:term#term->(term#term)list->bool)
                          ((s':term),(s:term))
                          (ilist'':(term#term)list)
                          ==> (?(x:(char)list) (ty:type).
                                   (s:term) =
                                   (Var:(char)list->type->term)
                                   (x:(char)list)
                                   (ty:type) /\
                                   (s':term) has_type (ty:type)) [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["ilist''"; "ilist'"]),54,57,59,62,64,67,66,70;
                      (t:term) has_type (rty:type) /\
                      (!(s:term) (s':term).
                           (MEM:term#term->(term#term)list->bool)
                           ((s':term),(s:term))
                           (ilist'':(term#term)list)
                           ==> (?(x:(char)list) (ty:type).
                                    (s:term) =
                                    (Var:(char)list->type->term)
                                    (x:(char)list)
                                    (ty:type) /\
                                    (s':term) has_type (ty:type))) [72]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),54,57,59,62,64,67,66,71;
                      (VSUBST:(term#term)list->term->term)
                      (ilist'':(term#term)list)
                      (t:term) has_type
                      (rty:type) [73]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),51,54,57,59,62,64,67,66,72;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (el 4 (CONJUNCTS has_type_RULES))),51,54,57,59,62,64,67,66,73;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),51,54,57,59,62,64,65;
                  ~(EX:(term#term->bool)->(term#term)list->bool)
                   (\((s':term),(s:term)).
                        (VFREE_IN:term->term->bool)
                        ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                        (s':term) /\
                        (VFREE_IN:term->term->bool) (s:term) (t:term))
                   (ilist':(term#term)list)
                  ==> (Abs:(char)list->type->term->term) (x:(char)list)
                      (ty:type)
                      (t':term) has_type
                      (Fun:type->type->type) (ty:type) (rty:type) [74]
                  proof
                    assume ~(EX:(term#term->bool)->(term#term)list->bool)
                            (\((s':term),(s:term)).
                                 (VFREE_IN:term->term->bool)
                                 ((Var:(char)list->type->term)
                                  (x:(char)list)
                                 (ty:type))
                                 (s':term) /\
                                 (VFREE_IN:term->term->bool) (s:term)
                                 (t:term))
                            (ilist':(term#term)list) [75];
                    !(s:term) (s':term).
                        ~((s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)) /\
                        (MEM:term#term->(term#term)list->bool)
                        ((s':term),(s:term))
                        (ilist:(term#term)list)
                        ==> (?(x:(char)list) (ty:type).
                                 (s:term) =
                                 (Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type) /\
                                 (s':term) has_type (ty:type)) [76]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [has_type_RULES]),54,57,59,62,75;
                    !(s:term) (s':term).
                        (MEM:term#term->(term#term)list->bool)
                        ((s':term),(s:term))
                        ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                         (\((s':term),(s:term)).
                              ~((s:term) =
                                (Var:(char)list->type->term)
                                (x:(char)list)
                                (ty:type)))
                        (ilist:(term#term)list))
                        ==> (?(x:(char)list) (ty:type).
                                 (s:term) =
                                 (Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type) /\
                                 (s':term) has_type (ty:type)) [77]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [MEM; MEM_FILTER]),54,57,59,62,75,76;
                    !(s:term) (s':term).
                        (MEM:term#term->(term#term)list->bool)
                        ((s':term),(s:term))
                        (ilist':(term#term)list)
                        ==> (?(x:(char)list) (ty:type).
                                 (s:term) =
                                 (Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type) /\
                                 (s':term) has_type (ty:type)) [78]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXPAND_TAC "ilist'"),54,57,59,62,75,77;
                    (t:term) has_type (rty:type) /\
                    (!(s:term) (s':term).
                         (MEM:term#term->(term#term)list->bool)
                         ((s':term),(s:term))
                         (ilist':(term#term)list)
                         ==> (?(x:(char)list) (ty:type).
                                  (s:term) =
                                  (Var:(char)list->type->term)
                                  (x:(char)list)
                                  (ty:type) /\
                                  (s':term) has_type (ty:type))) [79]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),54,57,59,62,75,78;
                    (VSUBST:(term#term)list->term->term)
                    (ilist':(term#term)list)
                    (t:term) has_type
                    (rty:type) [80]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),51,54,57,59,62,75,79;
                    (t':term) has_type (rty:type) [81]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "t'"),51,54,57,59,62,75,80;
                    (Abs:(char)list->type->term->term) (x:(char)list)
                    (ty:type)
                    (t':term) has_type
                    (Fun:type->type->type) (ty:type) (rty:type) [82]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (el 4 (CONJUNCTS has_type_RULES))),51,54,57,59,62,75,81;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),51,54,57,59,62,75,82;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),51,54,57,59,62,63,74;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC)),51,54,57,59,61;
              (?(rty:type).
                   (fty:type) =
                   (Fun:type->type->type) (ty:type) (rty:type) /\
                   (t:term) has_type (rty:type))
              ==> (if (EX:(term#term->bool)->(term#term)list->bool)
                      (\((s':term),(s:term)).
                           (VFREE_IN:term->term->bool)
                           ((Var:(char)list->type->term) (x:(char)list)
                           (ty:type))
                           (s':term) /\
                           (VFREE_IN:term->term->bool) (s:term)
                           (t:term))
                      (ilist':(term#term)list)
                   then let (z:(char)list) =
                            (VARIANT:term->(char)list->type->(char)list)
                            (t':term)
                            (x:(char)list)
                            (ty:type) in
                        let (ilist'':(term#term)list) =
                            (CONS:term#term->(term#term)list->(term#term)list)
                            ((Var:(char)list->type->term)
                             (z:(char)list)
                             (ty:type),
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type))
                            (ilist':(term#term)list) in
                        (Abs:(char)list->type->term->term)
                        (z:(char)list)
                        (ty:type)
                        ((VSUBST:(term#term)list->term->term)
                         (ilist'':(term#term)list)
                        (t:term))
                   else (Abs:(char)list->type->term->term)
                        (x:(char)list)
                        (ty:type)
                        (t':term)) has_type
                  (fty:type) [83]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "rty:type") MP_TAC)),51,54,57,59,60;
              (?(n:(char)list) (dty:type) (t':term) (rty:type).
                   (x:(char)list) = (n:(char)list) /\
                   (ty:type) = (dty:type) /\
                   (t:term) = (t':term) /\
                   (fty:type) =
                   (Fun:type->type->type) (dty:type) (rty:type) /\
                   (t':term) has_type (rty:type))
              ==> (if (EX:(term#term->bool)->(term#term)list->bool)
                      (\((s':term),(s:term)).
                           (VFREE_IN:term->term->bool)
                           ((Var:(char)list->type->term) (x:(char)list)
                           (ty:type))
                           (s':term) /\
                           (VFREE_IN:term->term->bool) (s:term)
                           (t:term))
                      (ilist':(term#term)list)
                   then let (z:(char)list) =
                            (VARIANT:term->(char)list->type->(char)list)
                            (t':term)
                            (x:(char)list)
                            (ty:type) in
                        let (ilist'':(term#term)list) =
                            (CONS:term#term->(term#term)list->(term#term)list)
                            ((Var:(char)list->type->term)
                             (z:(char)list)
                             (ty:type),
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type))
                            (ilist':(term#term)list) in
                        (Abs:(char)list->type->term->term)
                        (z:(char)list)
                        (ty:type)
                        ((VSUBST:(term#term)list->term->term)
                         (ilist'':(term#term)list)
                        (t:term))
                   else (Abs:(char)list->type->term->term)
                        (x:(char)list)
                        (ty:type)
                        (t':term)) has_type
                  (fty:type) [84]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),51,54,57,59,83;
              (?(n:(char)list).
                   (Abs:(char)list->type->term->term) (x:(char)list)
                   (ty:type)
                   (t:term) =
                   (Var:(char)list->type->term) (n:(char)list)
                   (fty:type)) \/
              (?(ty':type).
                   (Abs:(char)list->type->term->term) (x:(char)list)
                   (ty:type)
                   (t:term) =
                   (Equal:type->term) (ty':type) /\
                   (fty:type) =
                   (Fun:type->type->type) (ty':type)
                   ((Fun:type->type->type) (ty':type) (Bool:type))) \/
              (?(ty':type).
                   (Abs:(char)list->type->term->term) (x:(char)list)
                   (ty:type)
                   (t:term) =
                   (Select:type->term) (ty':type) /\
                   (fty:type) =
                   (Fun:type->type->type)
                   ((Fun:type->type->type) (ty':type) (Bool:type))
                   (ty':type)) \/
              (?(s:term) (t':term) (dty:type).
                   (Abs:(char)list->type->term->term) (x:(char)list)
                   (ty:type)
                   (t:term) =
                   (Comb:term->term->term) (s:term) (t':term) /\
                   (s:term) has_type
                   (Fun:type->type->type) (dty:type) (fty:type) /\
                   (t':term) has_type (dty:type)) \/
              (?(n:(char)list) (dty:type) (t':term) (rty:type).
                   (Abs:(char)list->type->term->term) (x:(char)list)
                   (ty:type)
                   (t:term) =
                   (Abs:(char)list->type->term->term) (n:(char)list)
                   (dty:type)
                   (t':term) /\
                   (fty:type) =
                   (Fun:type->type->type) (dty:type) (rty:type) /\
                   (t':term) has_type (rty:type))
              ==> (if (EX:(term#term->bool)->(term#term)list->bool)
                      (\((s':term),(s:term)).
                           (VFREE_IN:term->term->bool)
                           ((Var:(char)list->type->term) (x:(char)list)
                           (ty:type))
                           (s':term) /\
                           (VFREE_IN:term->term->bool) (s:term)
                           (t:term))
                      (ilist':(term#term)list)
                   then let (z:(char)list) =
                            (VARIANT:term->(char)list->type->(char)list)
                            (t':term)
                            (x:(char)list)
                            (ty:type) in
                        let (ilist'':(term#term)list) =
                            (CONS:term#term->(term#term)list->(term#term)list)
                            ((Var:(char)list->type->term)
                             (z:(char)list)
                             (ty:type),
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type))
                            (ilist':(term#term)list) in
                        (Abs:(char)list->type->term->term)
                        (z:(char)list)
                        (ty:type)
                        ((VSUBST:(term#term)list->term->term)
                         (ilist'':(term#term)list)
                        (t:term))
                   else (Abs:(char)list->type->term->term)
                        (x:(char)list)
                        (ty:type)
                        (t':term)) has_type
                  (fty:type) [85]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [term_DISTINCT; term_INJ; GSYM CONJ_ASSOC]),51,54,57,59,84;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [has_type_CASES]))),51,55,54,57,59,85;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (LET_TAC),51,55,54,57,58;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (LET_TAC),51,55,54,56;
      qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),51,53;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "fty:type"; parse_term "ilist:(term#term)list"]),51,52;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),50;
  !(a0:(char)list) (a1:type) (a2:term).
      (!(ty:type) (ilist:(term#term)list).
           (a2:term) has_type (ty:type) /\
           (!(s:term) (s':term).
                (MEM:term#term->(term#term)list->bool)
                ((s':term),(s:term))
                (ilist:(term#term)list)
                ==> (?(x:(char)list) (ty:type).
                         (s:term) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type) /\
                         (s':term) has_type (ty:type)))
           ==> (VSUBST:(term#term)list->term->term)
               (ilist:(term#term)list)
               (a2:term) has_type
               (ty:type))
      ==> (!(ty:type) (ilist:(term#term)list).
               (Abs:(char)list->type->term->term) (a0:(char)list)
               (a1:type)
               (a2:term) has_type
               (ty:type) /\
               (!(s:term) (s':term).
                    (MEM:term#term->(term#term)list->bool)
                    ((s':term),(s:term))
                    (ilist:(term#term)list)
                    ==> (?(x:(char)list) (ty:type).
                             (s:term) =
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type) /\
                             (s':term) has_type (ty:type)))
               ==> (let (ilist':(term#term)list) =
                        (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                        (\((s':term),(s:term)).
                             ~((s:term) =
                               (Var:(char)list->type->term)
                               (a0:(char)list)
                               (a1:type)))
                        (ilist:(term#term)list) in
                    let (t':term) =
                        (VSUBST:(term#term)list->term->term)
                        (ilist':(term#term)list)
                        (a2:term) in
                    if (EX:(term#term->bool)->(term#term)list->bool)
                       (\((s':term),(s:term)).
                            (VFREE_IN:term->term->bool)
                            ((Var:(char)list->type->term)
                             (a0:(char)list)
                            (a1:type))
                            (s':term) /\
                            (VFREE_IN:term->term->bool) (s:term)
                            (a2:term))
                       (ilist':(term#term)list)
                    then let (z:(char)list) =
                             (VARIANT:term->(char)list->type->(char)list)
                             (t':term)
                             (a0:(char)list)
                             (a1:type) in
                         let (ilist'':(term#term)list) =
                             (CONS:term#term->(term#term)list->(term#term)list)
                             ((Var:(char)list->type->term)
                              (z:(char)list)
                              (a1:type),
                              (Var:(char)list->type->term)
                              (a0:(char)list)
                              (a1:type))
                             (ilist':(term#term)list) in
                         (Abs:(char)list->type->term->term)
                         (z:(char)list)
                         (a1:type)
                         ((VSUBST:(term#term)list->term->term)
                          (ilist'':(term#term)list)
                         (a2:term))
                    else (Abs:(char)list->type->term->term)
                         (a0:(char)list)
                         (a1:type)
                         (t':term)) has_type
                   (ty:type)) [86] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x:string"; parse_term "ty:type"; parse_term "t:term"]),49;
  (!(a0:(char)list) (a1:type) (ty:type) (ilist:(term#term)list).
       (Var:(char)list->type->term) (a0:(char)list) (a1:type) has_type
       (ty:type) /\
       (!(s:term) (s':term).
            (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
            (ilist:(term#term)list)
            ==> (?(x:(char)list) (ty:type).
                     (s:term) =
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type) /\
                     (s':term) has_type (ty:type)))
       ==> (REV_ASSOCD:term->(term#term)list->term->term)
           ((Var:(char)list->type->term) (a0:(char)list) (a1:type))
           (ilist:(term#term)list)
           ((Var:(char)list->type->term) (a0:(char)list) (a1:type)) has_type
           (ty:type)) /\
  (!(a:type) (ty:type) (ilist:(term#term)list).
       (Equal:type->term) (a:type) has_type (ty:type) /\
       (!(s:term) (s':term).
            (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
            (ilist:(term#term)list)
            ==> (?(x:(char)list) (ty:type).
                     (s:term) =
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type) /\
                     (s':term) has_type (ty:type)))
       ==> (Equal:type->term) (a:type) has_type (ty:type)) /\
  (!(a:type) (ty:type) (ilist:(term#term)list).
       (Select:type->term) (a:type) has_type (ty:type) /\
       (!(s:term) (s':term).
            (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
            (ilist:(term#term)list)
            ==> (?(x:(char)list) (ty:type).
                     (s:term) =
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type) /\
                     (s':term) has_type (ty:type)))
       ==> (Select:type->term) (a:type) has_type (ty:type)) /\
  (!(a0:term) (a1:term).
       (!(ty:type) (ilist:(term#term)list).
            (a0:term) has_type (ty:type) /\
            (!(s:term) (s':term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (ilist:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type) /\
                          (s':term) has_type (ty:type)))
            ==> (VSUBST:(term#term)list->term->term)
                (ilist:(term#term)list)
                (a0:term) has_type
                (ty:type)) /\
       (!(ty:type) (ilist:(term#term)list).
            (a1:term) has_type (ty:type) /\
            (!(s:term) (s':term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (ilist:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type) /\
                          (s':term) has_type (ty:type)))
            ==> (VSUBST:(term#term)list->term->term)
                (ilist:(term#term)list)
                (a1:term) has_type
                (ty:type))
       ==> (!(ty:type) (ilist:(term#term)list).
                (Comb:term->term->term) (a0:term) (a1:term) has_type
                (ty:type) /\
                (!(s:term) (s':term).
                     (MEM:term#term->(term#term)list->bool)
                     ((s':term),(s:term))
                     (ilist:(term#term)list)
                     ==> (?(x:(char)list) (ty:type).
                              (s:term) =
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type) /\
                              (s':term) has_type (ty:type)))
                ==> (Comb:term->term->term)
                    ((VSUBST:(term#term)list->term->term)
                     (ilist:(term#term)list)
                    (a0:term))
                    ((VSUBST:(term#term)list->term->term)
                     (ilist:(term#term)list)
                    (a1:term)) has_type
                    (ty:type))) /\
  (!(a0:(char)list) (a1:type) (a2:term).
       (!(ty:type) (ilist:(term#term)list).
            (a2:term) has_type (ty:type) /\
            (!(s:term) (s':term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (ilist:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type) /\
                          (s':term) has_type (ty:type)))
            ==> (VSUBST:(term#term)list->term->term)
                (ilist:(term#term)list)
                (a2:term) has_type
                (ty:type))
       ==> (!(ty:type) (ilist:(term#term)list).
                (Abs:(char)list->type->term->term) (a0:(char)list)
                (a1:type)
                (a2:term) has_type
                (ty:type) /\
                (!(s:term) (s':term).
                     (MEM:term#term->(term#term)list->bool)
                     ((s':term),(s:term))
                     (ilist:(term#term)list)
                     ==> (?(x:(char)list) (ty:type).
                              (s:term) =
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type) /\
                              (s':term) has_type (ty:type)))
                ==> (let (ilist':(term#term)list) =
                         (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                         (\((s':term),(s:term)).
                              ~((s:term) =
                                (Var:(char)list->type->term)
                                (a0:(char)list)
                                (a1:type)))
                         (ilist:(term#term)list) in
                     let (t':term) =
                         (VSUBST:(term#term)list->term->term)
                         (ilist':(term#term)list)
                         (a2:term) in
                     if (EX:(term#term->bool)->(term#term)list->bool)
                        (\((s':term),(s:term)).
                             (VFREE_IN:term->term->bool)
                             ((Var:(char)list->type->term)
                              (a0:(char)list)
                             (a1:type))
                             (s':term) /\
                             (VFREE_IN:term->term->bool) (s:term)
                             (a2:term))
                        (ilist':(term#term)list)
                     then let (z:(char)list) =
                              (VARIANT:term->(char)list->type->(char)list)
                              (t':term)
                              (a0:(char)list)
                              (a1:type) in
                          let (ilist'':(term#term)list) =
                              (CONS:term#term->(term#term)list->(term#term)list)
                              ((Var:(char)list->type->term)
                               (z:(char)list)
                               (a1:type),
                               (Var:(char)list->type->term)
                               (a0:(char)list)
                               (a1:type))
                              (ilist':(term#term)list) in
                          (Abs:(char)list->type->term->term)
                          (z:(char)list)
                          (a1:type)
                          ((VSUBST:(term#term)list->term->term)
                           (ilist'':(term#term)list)
                          (a2:term))
                     else (Abs:(char)list->type->term->term)
                          (a0:(char)list)
                          (a1:type)
                          (t':term)) has_type
                    (ty:type))) [87]
    by MIZ3_HOL_BRANCHES [] 5 (REPEAT CONJ_TAC),27,28,29,48,86;
  (!(a0:(char)list) (a1:type) (ty:type) (ilist:(term#term)list).
       (Var:(char)list->type->term) (a0:(char)list) (a1:type) has_type
       (ty:type) /\
       (!(s:term) (s':term).
            (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
            (ilist:(term#term)list)
            ==> (?(x:(char)list) (ty:type).
                     (s:term) =
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type) /\
                     (s':term) has_type (ty:type)))
       ==> (VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
           ((Var:(char)list->type->term) (a0:(char)list) (a1:type)) has_type
           (ty:type)) /\
  (!(a:type) (ty:type) (ilist:(term#term)list).
       (Equal:type->term) (a:type) has_type (ty:type) /\
       (!(s:term) (s':term).
            (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
            (ilist:(term#term)list)
            ==> (?(x:(char)list) (ty:type).
                     (s:term) =
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type) /\
                     (s':term) has_type (ty:type)))
       ==> (VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
           ((Equal:type->term) (a:type)) has_type
           (ty:type)) /\
  (!(a:type) (ty:type) (ilist:(term#term)list).
       (Select:type->term) (a:type) has_type (ty:type) /\
       (!(s:term) (s':term).
            (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
            (ilist:(term#term)list)
            ==> (?(x:(char)list) (ty:type).
                     (s:term) =
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type) /\
                     (s':term) has_type (ty:type)))
       ==> (VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
           ((Select:type->term) (a:type)) has_type
           (ty:type)) /\
  (!(a0:term) (a1:term).
       (!(ty:type) (ilist:(term#term)list).
            (a0:term) has_type (ty:type) /\
            (!(s:term) (s':term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (ilist:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type) /\
                          (s':term) has_type (ty:type)))
            ==> (VSUBST:(term#term)list->term->term)
                (ilist:(term#term)list)
                (a0:term) has_type
                (ty:type)) /\
       (!(ty:type) (ilist:(term#term)list).
            (a1:term) has_type (ty:type) /\
            (!(s:term) (s':term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (ilist:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type) /\
                          (s':term) has_type (ty:type)))
            ==> (VSUBST:(term#term)list->term->term)
                (ilist:(term#term)list)
                (a1:term) has_type
                (ty:type))
       ==> (!(ty:type) (ilist:(term#term)list).
                (Comb:term->term->term) (a0:term) (a1:term) has_type
                (ty:type) /\
                (!(s:term) (s':term).
                     (MEM:term#term->(term#term)list->bool)
                     ((s':term),(s:term))
                     (ilist:(term#term)list)
                     ==> (?(x:(char)list) (ty:type).
                              (s:term) =
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type) /\
                              (s':term) has_type (ty:type)))
                ==> (VSUBST:(term#term)list->term->term)
                    (ilist:(term#term)list)
                    ((Comb:term->term->term) (a0:term) (a1:term)) has_type
                    (ty:type))) /\
  (!(a0:(char)list) (a1:type) (a2:term).
       (!(ty:type) (ilist:(term#term)list).
            (a2:term) has_type (ty:type) /\
            (!(s:term) (s':term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (ilist:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type) /\
                          (s':term) has_type (ty:type)))
            ==> (VSUBST:(term#term)list->term->term)
                (ilist:(term#term)list)
                (a2:term) has_type
                (ty:type))
       ==> (!(ty:type) (ilist:(term#term)list).
                (Abs:(char)list->type->term->term) (a0:(char)list)
                (a1:type)
                (a2:term) has_type
                (ty:type) /\
                (!(s:term) (s':term).
                     (MEM:term#term->(term#term)list->bool)
                     ((s':term),(s:term))
                     (ilist:(term#term)list)
                     ==> (?(x:(char)list) (ty:type).
                              (s:term) =
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type) /\
                              (s':term) has_type (ty:type)))
                ==> (VSUBST:(term#term)list->term->term)
                    (ilist:(term#term)list)
                    ((Abs:(char)list->type->term->term) (a0:(char)list)
                     (a1:type)
                    (a2:term)) has_type
                    (ty:type))) [88]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [VSUBST]),87;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),88;
|miz}));;

let VSUBST_WELLTYPED = Miz3_inline.prove
 (`!tm ty ilist.
        welltyped tm /\
        (!s s'. MEM (s',s) ilist ==> ?x ty. (s = Var x ty) /\ s' has_type ty)
        ==> welltyped (VSUBST ilist tm)`,
  ("@binding:Model/syntax.ml:425:4:VSUBST_WELLTYPED:0", {miz|!(tm:term) (ty:?175582) (ilist:(term#term)list).
    (welltyped:term->bool) (tm:term) /\
    (!(s:term) (s':term).
         (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
         (ilist:(term#term)list)
         ==> (?(x:(char)list) (ty:type).
                  (s:term) =
                  (Var:(char)list->type->term) (x:(char)list) (ty:type) /\
                  (s':term) has_type (ty:type)))
    ==> (welltyped:term->bool)
        ((VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
        (tm:term)) [1] by MESON_TAC [VSUBST_HAS_TYPE; welltyped];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Right set of free variables.                                              *)
(* ------------------------------------------------------------------------- *)

let REV_ASSOCD_FILTER = Miz3_inline.prove
 (`!l:(B#A)list a b d.
        REV_ASSOCD a (FILTER (\(y,x). P x) l) b =
            if P a then REV_ASSOCD a l b else b`,
  ("@binding:Model/syntax.ml:436:4:REV_ASSOCD_FILTER:0", {miz|parameter P be A->bool;
!(l:(B#A)list) (a:A) (b:B) (d:?175650).
    (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
    ((FILTER:(B#A->bool)->(B#A)list->(B#A)list)
     (\((y:B),(x:A)). (P:A->bool) (x:A))
    (l:(B#A)list))
    (b:B) =
    (if (P:A->bool) (a:A)
     then (REV_ASSOCD:A->(B#A)list->B->B) (a:A) (l:(B#A)list) (b:B)
     else (b:B)) [1]
proof
  !(y:B) (x:A) (l:(B#A)list).
      (!(a:A) (b:B).
           (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
           ((FILTER:(B#A->bool)->(B#A)list->(B#A)list)
            (\((y:B),(x:A)). (P:A->bool) (x:A))
           (l:(B#A)list))
           (b:B) =
           (if (P:A->bool) (a:A)
            then (REV_ASSOCD:A->(B#A)list->B->B) (a:A) (l:(B#A)list)
                 (b:B)
            else (b:B)))
      ==> (!(a:A) (b:B).
               (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
               (if (P:A->bool) (x:A)
                then (CONS:B#A->(B#A)list->(B#A)list) ((y:B),(x:A))
                     ((FILTER:(B#A->bool)->(B#A)list->(B#A)list)
                      (\((y:B),(x:A)). (P:A->bool) (x:A))
                     (l:(B#A)list))
                else (FILTER:(B#A->bool)->(B#A)list->(B#A)list)
                     (\((y:B),(x:A)). (P:A->bool) (x:A))
                     (l:(B#A)list))
               (b:B) =
               (if (P:A->bool) (a:A)
                then (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
                     ((CONS:B#A->(B#A)list->(B#A)list) ((y:B),(x:A))
                     (l:(B#A)list))
                     (b:B)
                else (b:B))) [2]
  proof
    let y be B;
    let x be A;
    let l be (B#A)list;
    !(a:A) (b:B).
        (!(a:A) (b:B).
             (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
             ((FILTER:(B#A->bool)->(B#A)list->(B#A)list)
              (\((y:B),(x:A)). (P:A->bool) (x:A))
             (l:(B#A)list))
             (b:B) =
             (if (P:A->bool) (a:A)
              then (REV_ASSOCD:A->(B#A)list->B->B) (a:A) (l:(B#A)list)
                   (b:B)
              else (b:B)))
        ==> (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
            (if (P:A->bool) (x:A)
             then (CONS:B#A->(B#A)list->(B#A)list) ((y:B),(x:A))
                  ((FILTER:(B#A->bool)->(B#A)list->(B#A)list)
                   (\((y:B),(x:A)). (P:A->bool) (x:A))
                  (l:(B#A)list))
             else (FILTER:(B#A->bool)->(B#A)list->(B#A)list)
                  (\((y:B),(x:A)). (P:A->bool) (x:A))
                  (l:(B#A)list))
            (b:B) =
            (if (P:A->bool) (a:A)
             then (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
                  ((CONS:B#A->(B#A)list->(B#A)list) ((y:B),(x:A))
                  (l:(B#A)list))
                  (b:B)
             else (b:B)) [3]
    proof
      let a be A;
      let b be B;
      assume !(a:A) (b:B).
                 (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
                 ((FILTER:(B#A->bool)->(B#A)list->(B#A)list)
                  (\((y:B),(x:A)). (P:A->bool) (x:A))
                 (l:(B#A)list))
                 (b:B) =
                 (if (P:A->bool) (a:A)
                  then (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
                       (l:(B#A)list)
                       (b:B)
                  else (b:B)) [4];
      (P:A->bool) (x:A)
      ==> (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
          (if (P:A->bool) (x:A)
           then (CONS:B#A->(B#A)list->(B#A)list) ((y:B),(x:A))
                ((FILTER:(B#A->bool)->(B#A)list->(B#A)list)
                 (\((y:B),(x:A)). (P:A->bool) (x:A))
                (l:(B#A)list))
           else (FILTER:(B#A->bool)->(B#A)list->(B#A)list)
                (\((y:B),(x:A)). (P:A->bool) (x:A))
                (l:(B#A)list))
          (b:B) =
          (if (P:A->bool) (a:A)
           then if (x:A) = (a:A)
                then (y:B)
                else (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
                     (l:(B#A)list)
                     (b:B)
           else (b:B)) [5]
      proof
        assume (P:A->bool) (x:A) [6];
        (if (x:A) = (a:A)
         then (y:B)
         else if (P:A->bool) (a:A)
              then (REV_ASSOCD:A->(B#A)list->B->B) (a:A) (l:(B#A)list)
                   (b:B)
              else (b:B)) =
        (if (P:A->bool) (a:A)
         then if (x:A) = (a:A)
              then (y:B)
              else (REV_ASSOCD:A->(B#A)list->B->B) (a:A) (l:(B#A)list)
                   (b:B)
         else (b:B)) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,6;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REV_ASSOCD]),4,6,7;
      ~(P:A->bool) (x:A)
      ==> (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
          (if (P:A->bool) (x:A)
           then (CONS:B#A->(B#A)list->(B#A)list) ((y:B),(x:A))
                ((FILTER:(B#A->bool)->(B#A)list->(B#A)list)
                 (\((y:B),(x:A)). (P:A->bool) (x:A))
                (l:(B#A)list))
           else (FILTER:(B#A->bool)->(B#A)list->(B#A)list)
                (\((y:B),(x:A)). (P:A->bool) (x:A))
                (l:(B#A)list))
          (b:B) =
          (if (P:A->bool) (a:A)
           then if (x:A) = (a:A)
                then (y:B)
                else (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
                     (l:(B#A)list)
                     (b:B)
           else (b:B)) [8]
      proof
        assume ~(P:A->bool) (x:A) [9];
        (if (P:A->bool) (a:A)
         then (REV_ASSOCD:A->(B#A)list->B->B) (a:A) (l:(B#A)list) (b:B)
         else (b:B)) =
        (if (P:A->bool) (a:A)
         then if (x:A) = (a:A)
              then (y:B)
              else (REV_ASSOCD:A->(B#A)list->B->B) (a:A) (l:(B#A)list)
                   (b:B)
         else (b:B)) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REV_ASSOCD]),4,9,10;
      (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
      (if (P:A->bool) (x:A)
       then (CONS:B#A->(B#A)list->(B#A)list) ((y:B),(x:A))
            ((FILTER:(B#A->bool)->(B#A)list->(B#A)list)
             (\((y:B),(x:A)). (P:A->bool) (x:A))
            (l:(B#A)list))
       else (FILTER:(B#A->bool)->(B#A)list->(B#A)list)
            (\((y:B),(x:A)). (P:A->bool) (x:A))
            (l:(B#A)list))
      (b:B) =
      (if (P:A->bool) (a:A)
       then if (x:A) = (a:A)
            then (y:B)
            else (REV_ASSOCD:A->(B#A)list->B->B) (a:A) (l:(B#A)list)
                 (b:B)
       else (b:B)) [11]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(P:A->bool) x")),4,5,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REV_ASSOCD]),4,11;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
  !(p1:B) (p2:A) (a1:(B#A)list).
      (!(a:A) (b:B).
           (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
           ((FILTER:(B#A->bool)->(B#A)list->(B#A)list)
            (\((y:B),(x:A)). (P:A->bool) (x:A))
           (a1:(B#A)list))
           (b:B) =
           (if (P:A->bool) (a:A)
            then (REV_ASSOCD:A->(B#A)list->B->B) (a:A) (a1:(B#A)list)
                 (b:B)
            else (b:B)))
      ==> (!(a:A) (b:B).
               (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
               (if (P:A->bool) (p2:A)
                then (CONS:B#A->(B#A)list->(B#A)list) ((p1:B),(p2:A))
                     ((FILTER:(B#A->bool)->(B#A)list->(B#A)list)
                      (\((y:B),(x:A)). (P:A->bool) (x:A))
                     (a1:(B#A)list))
                else (FILTER:(B#A->bool)->(B#A)list->(B#A)list)
                     (\((y:B),(x:A)). (P:A->bool) (x:A))
                     (a1:(B#A)list))
               (b:B) =
               (if (P:A->bool) (a:A)
                then (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
                     ((CONS:B#A->(B#A)list->(B#A)list) ((p1:B),(p2:A))
                     (a1:(B#A)list))
                     (b:B)
                else (b:B))) [12] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "y:B"; parse_term "x:A"; parse_term "l:(B#A)list"]),2;
  !(a0:B#A) (a1:(B#A)list).
      (!(a:A) (b:B).
           (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
           ((FILTER:(B#A->bool)->(B#A)list->(B#A)list)
            (\((y:B),(x:A)). (P:A->bool) (x:A))
           (a1:(B#A)list))
           (b:B) =
           (if (P:A->bool) (a:A)
            then (REV_ASSOCD:A->(B#A)list->B->B) (a:A) (a1:(B#A)list)
                 (b:B)
            else (b:B)))
      ==> (!(a:A) (b:B).
               (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
               (if (\((y:B),(x:A)). (P:A->bool) (x:A)) (a0:B#A)
                then (CONS:B#A->(B#A)list->(B#A)list) (a0:B#A)
                     ((FILTER:(B#A->bool)->(B#A)list->(B#A)list)
                      (\((y:B),(x:A)). (P:A->bool) (x:A))
                     (a1:(B#A)list))
                else (FILTER:(B#A->bool)->(B#A)list->(B#A)list)
                     (\((y:B),(x:A)). (P:A->bool) (x:A))
                     (a1:(B#A)list))
               (b:B) =
               (if (P:A->bool) (a:A)
                then (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
                     ((CONS:B#A->(B#A)list->(B#A)list) (a0:B#A)
                     (a1:(B#A)list))
                     (b:B)
                else (b:B))) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM]),12;
  (!(a:A) (b:B) (d:?175650).
       (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
       ((FILTER:(B#A->bool)->(B#A)list->(B#A)list)
        (\((y:B),(x:A)). (P:A->bool) (x:A))
       [])
       (b:B) =
       (if (P:A->bool) (a:A)
        then (REV_ASSOCD:A->(B#A)list->B->B) (a:A) [] (b:B)
        else (b:B))) /\
  (!(a0:B#A) (a1:(B#A)list).
       (!(a:A) (b:B) (d:?175650).
            (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
            ((FILTER:(B#A->bool)->(B#A)list->(B#A)list)
             (\((y:B),(x:A)). (P:A->bool) (x:A))
            (a1:(B#A)list))
            (b:B) =
            (if (P:A->bool) (a:A)
             then (REV_ASSOCD:A->(B#A)list->B->B) (a:A) (a1:(B#A)list)
                  (b:B)
             else (b:B)))
       ==> (!(a:A) (b:B) (d:?175650).
                (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
                ((FILTER:(B#A->bool)->(B#A)list->(B#A)list)
                 (\((y:B),(x:A)). (P:A->bool) (x:A))
                ((CONS:B#A->(B#A)list->(B#A)list) (a0:B#A)
                (a1:(B#A)list)))
                (b:B) =
                (if (P:A->bool) (a:A)
                 then (REV_ASSOCD:A->(B#A)list->B->B) (a:A)
                      ((CONS:B#A->(B#A)list->(B#A)list) (a0:B#A)
                      (a1:(B#A)list))
                      (b:B)
                 else (b:B)))) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REV_ASSOCD; FILTER; COND_ID]),13;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC list_INDUCT),14;
|miz}));;

let VFREE_IN_VSUBST = Miz3_inline.prove
 (`!tm u uty ilist.
      VFREE_IN (Var u uty) (VSUBST ilist tm) <=>
        ?y ty. VFREE_IN (Var y ty) tm /\
               VFREE_IN (Var u uty) (REV_ASSOCD (Var y ty) ilist (Var y ty))`,
  ("@binding:Model/syntax.ml:448:4:VFREE_IN_VSUBST:0", {miz|!(tm:term) (u:(char)list) (uty:type) (ilist:(term#term)list).
    (VFREE_IN:term->term->bool)
    ((Var:(char)list->type->term) (u:(char)list) (uty:type))
    ((VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
    (tm:term)) =
    (?(y:(char)list) (ty:type).
         (VFREE_IN:term->term->bool)
         ((Var:(char)list->type->term) (y:(char)list) (ty:type))
         (tm:term) /\
         (VFREE_IN:term->term->bool)
         ((Var:(char)list->type->term) (u:(char)list) (uty:type))
         ((REV_ASSOCD:term->(term#term)list->term->term)
          ((Var:(char)list->type->term) (y:(char)list) (ty:type))
          (ilist:(term#term)list)
         ((Var:(char)list->type->term) (y:(char)list) (ty:type)))) [1]
proof
  !(a0:(char)list) (a1:type) (u:(char)list) (uty:type) 
      (ilist:(term#term)list).
      (VFREE_IN:term->term->bool)
      ((Var:(char)list->type->term) (u:(char)list) (uty:type))
      ((REV_ASSOCD:term->(term#term)list->term->term)
       ((Var:(char)list->type->term) (a0:(char)list) (a1:type))
       (ilist:(term#term)list)
      ((Var:(char)list->type->term) (a0:(char)list) (a1:type))) =
      (?(y:(char)list) (ty:type).
           (Var:(char)list->type->term) (a0:(char)list) (a1:type) =
           (Var:(char)list->type->term) (y:(char)list) (ty:type) /\
           (VFREE_IN:term->term->bool)
           ((Var:(char)list->type->term) (u:(char)list) (uty:type))
           ((REV_ASSOCD:term->(term#term)list->term->term)
            ((Var:(char)list->type->term) (y:(char)list) (ty:type))
            (ilist:(term#term)list)
           ((Var:(char)list->type->term) (y:(char)list) (ty:type)))) [2]
    by MESON_TAC [term_INJ];
  !(a0:term) (a1:term) (u:(char)list) (uty:type) (ilist:(term#term)list).
      (!(u:(char)list) (uty:type) (ilist:(term#term)list).
           (VFREE_IN:term->term->bool)
           ((Var:(char)list->type->term) (u:(char)list) (uty:type))
           ((VSUBST:(term#term)list->term->term)
            (ilist:(term#term)list)
           (a1:term)) =
           (?(y:(char)list) (ty:type).
                (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (y:(char)list) (ty:type))
                (a1:term) /\
                (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (u:(char)list)
                (uty:type))
                ((REV_ASSOCD:term->(term#term)list->term->term)
                 ((Var:(char)list->type->term) (y:(char)list)
                 (ty:type))
                 (ilist:(term#term)list)
                ((Var:(char)list->type->term) (y:(char)list) (ty:type)))))
      ==> (!(u:(char)list) (uty:type) (ilist:(term#term)list).
               (VFREE_IN:term->term->bool)
               ((Var:(char)list->type->term) (u:(char)list) (uty:type))
               ((VSUBST:(term#term)list->term->term)
                (ilist:(term#term)list)
               (a0:term)) =
               (?(y:(char)list) (ty:type).
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty:type))
                    (a0:term) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (u:(char)list)
                    (uty:type))
                    ((REV_ASSOCD:term->(term#term)list->term->term)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty:type))
                     (ilist:(term#term)list)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty:type)))))
      ==> ((VFREE_IN:term->term->bool)
           ((Var:(char)list->type->term) (u:(char)list) (uty:type))
           ((VSUBST:(term#term)list->term->term)
            (ilist:(term#term)list)
           (a0:term)) \/
           (VFREE_IN:term->term->bool)
           ((Var:(char)list->type->term) (u:(char)list) (uty:type))
           ((VSUBST:(term#term)list->term->term)
            (ilist:(term#term)list)
           (a1:term))) =
          (?(y:(char)list) (ty:type).
               ((VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (y:(char)list) (ty:type))
                (a0:term) \/
                (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (y:(char)list) (ty:type))
                (a1:term)) /\
               (VFREE_IN:term->term->bool)
               ((Var:(char)list->type->term) (u:(char)list) (uty:type))
               ((REV_ASSOCD:term->(term#term)list->term->term)
                ((Var:(char)list->type->term) (y:(char)list) (ty:type))
                (ilist:(term#term)list)
               ((Var:(char)list->type->term) (y:(char)list) (ty:type)))) [3]
  proof
    let a0 a1 be term;
    let u be (char)list;
    let uty be type;
    let ilist be (term#term)list;
    assume !(u:(char)list) (uty:type) (ilist:(term#term)list).
               (VFREE_IN:term->term->bool)
               ((Var:(char)list->type->term) (u:(char)list) (uty:type))
               ((VSUBST:(term#term)list->term->term)
                (ilist:(term#term)list)
               (a1:term)) =
               (?(y:(char)list) (ty:type).
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty:type))
                    (a1:term) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (u:(char)list)
                    (uty:type))
                    ((REV_ASSOCD:term->(term#term)list->term->term)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty:type))
                     (ilist:(term#term)list)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty:type)))) [4];
    assume !(u:(char)list) (uty:type) (ilist:(term#term)list).
               (VFREE_IN:term->term->bool)
               ((Var:(char)list->type->term) (u:(char)list) (uty:type))
               ((VSUBST:(term#term)list->term->term)
                (ilist:(term#term)list)
               (a0:term)) =
               (?(y:(char)list) (ty:type).
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty:type))
                    (a0:term) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (u:(char)list)
                    (uty:type))
                    ((REV_ASSOCD:term->(term#term)list->term->term)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty:type))
                     (ilist:(term#term)list)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty:type)))) [5];
    ((?(y:(char)list) (ty:type).
          (VFREE_IN:term->term->bool)
          ((Var:(char)list->type->term) (y:(char)list) (ty:type))
          (a0:term) /\
          (VFREE_IN:term->term->bool)
          ((Var:(char)list->type->term) (u:(char)list) (uty:type))
          ((REV_ASSOCD:term->(term#term)list->term->term)
           ((Var:(char)list->type->term) (y:(char)list) (ty:type))
           (ilist:(term#term)list)
          ((Var:(char)list->type->term) (y:(char)list) (ty:type)))) \/
     (?(y:(char)list) (ty:type).
          (VFREE_IN:term->term->bool)
          ((Var:(char)list->type->term) (y:(char)list) (ty:type))
          (a1:term) /\
          (VFREE_IN:term->term->bool)
          ((Var:(char)list->type->term) (u:(char)list) (uty:type))
          ((REV_ASSOCD:term->(term#term)list->term->term)
           ((Var:(char)list->type->term) (y:(char)list) (ty:type))
           (ilist:(term#term)list)
          ((Var:(char)list->type->term) (y:(char)list) (ty:type))))) =
    (?(y:(char)list) (ty:type).
         ((VFREE_IN:term->term->bool)
          ((Var:(char)list->type->term) (y:(char)list) (ty:type))
          (a0:term) \/
          (VFREE_IN:term->term->bool)
          ((Var:(char)list->type->term) (y:(char)list) (ty:type))
          (a1:term)) /\
         (VFREE_IN:term->term->bool)
         ((Var:(char)list->type->term) (u:(char)list) (uty:type))
         ((REV_ASSOCD:term->(term#term)list->term->term)
          ((Var:(char)list->type->term) (y:(char)list) (ty:type))
          (ilist:(term#term)list)
         ((Var:(char)list->type->term) (y:(char)list) (ty:type)))) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),5,4;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,4,6;
  !(a0:term) (a1:term).
      (!(u:(char)list) (uty:type) (ilist:(term#term)list).
           (VFREE_IN:term->term->bool)
           ((Var:(char)list->type->term) (u:(char)list) (uty:type))
           ((VSUBST:(term#term)list->term->term)
            (ilist:(term#term)list)
           (a0:term)) =
           (?(y:(char)list) (ty:type).
                (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (y:(char)list) (ty:type))
                (a0:term) /\
                (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (u:(char)list)
                (uty:type))
                ((REV_ASSOCD:term->(term#term)list->term->term)
                 ((Var:(char)list->type->term) (y:(char)list)
                 (ty:type))
                 (ilist:(term#term)list)
                ((Var:(char)list->type->term) (y:(char)list) (ty:type))))) /\
      (!(u:(char)list) (uty:type) (ilist:(term#term)list).
           (VFREE_IN:term->term->bool)
           ((Var:(char)list->type->term) (u:(char)list) (uty:type))
           ((VSUBST:(term#term)list->term->term)
            (ilist:(term#term)list)
           (a1:term)) =
           (?(y:(char)list) (ty:type).
                (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (y:(char)list) (ty:type))
                (a1:term) /\
                (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (u:(char)list)
                (uty:type))
                ((REV_ASSOCD:term->(term#term)list->term->term)
                 ((Var:(char)list->type->term) (y:(char)list)
                 (ty:type))
                 (ilist:(term#term)list)
                ((Var:(char)list->type->term) (y:(char)list) (ty:type)))))
      ==> (!(u:(char)list) (uty:type) (ilist:(term#term)list).
               ((VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (u:(char)list)
                (uty:type))
                ((VSUBST:(term#term)list->term->term)
                 (ilist:(term#term)list)
                (a0:term)) \/
                (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (u:(char)list)
                (uty:type))
                ((VSUBST:(term#term)list->term->term)
                 (ilist:(term#term)list)
                (a1:term))) =
               (?(y:(char)list) (ty:type).
                    ((VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty:type))
                     (a0:term) \/
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty:type))
                     (a1:term)) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (u:(char)list)
                    (uty:type))
                    ((REV_ASSOCD:term->(term#term)list->term->term)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty:type))
                     (ilist:(term#term)list)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty:type))))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
  !(x:(char)list) (ty:type) (t:term).
      (!(u:(char)list) (uty:type) (ilist:(term#term)list).
           (VFREE_IN:term->term->bool)
           ((Var:(char)list->type->term) (u:(char)list) (uty:type))
           ((VSUBST:(term#term)list->term->term)
            (ilist:(term#term)list)
           (t:term)) =
           (?(y:(char)list) (ty:type).
                (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (y:(char)list) (ty:type))
                (t:term) /\
                (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (u:(char)list)
                (uty:type))
                ((REV_ASSOCD:term->(term#term)list->term->term)
                 ((Var:(char)list->type->term) (y:(char)list)
                 (ty:type))
                 (ilist:(term#term)list)
                ((Var:(char)list->type->term) (y:(char)list) (ty:type)))))
      ==> (!(u:(char)list) (uty:type) (ilist:(term#term)list).
               (VFREE_IN:term->term->bool)
               ((Var:(char)list->type->term) (u:(char)list) (uty:type))
               (let (ilist':(term#term)list) =
                    (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                    (\((s':term),(s:term)).
                         ~((s:term) =
                           (Var:(char)list->type->term) (x:(char)list)
                           (ty:type)))
                    (ilist:(term#term)list) in
                let (t':term) =
                    (VSUBST:(term#term)list->term->term)
                    (ilist':(term#term)list)
                    (t:term) in
                if (EX:(term#term->bool)->(term#term)list->bool)
                   (\((s':term),(s:term)).
                        (VFREE_IN:term->term->bool)
                        ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                        (s':term) /\
                        (VFREE_IN:term->term->bool) (s:term) (t:term))
                   (ilist':(term#term)list)
                then let (z:(char)list) =
                         (VARIANT:term->(char)list->type->(char)list)
                         (t':term)
                         (x:(char)list)
                         (ty:type) in
                     let (ilist'':(term#term)list) =
                         (CONS:term#term->(term#term)list->(term#term)list)
                         ((Var:(char)list->type->term) (z:(char)list)
                          (ty:type),
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type))
                         (ilist':(term#term)list) in
                     (Abs:(char)list->type->term->term) (z:(char)list)
                     (ty:type)
                     ((VSUBST:(term#term)list->term->term)
                      (ilist'':(term#term)list)
                     (t:term))
                else (Abs:(char)list->type->term->term) (x:(char)list)
                     (ty:type)
                     (t':term)) =
               (?(y:(char)list) (ty':type).
                    (~((Var:(char)list->type->term) (x:(char)list)
                       (ty:type) =
                       (Var:(char)list->type->term) (y:(char)list)
                       (ty':type)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty':type))
                     (t:term)) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (u:(char)list)
                    (uty:type))
                    ((REV_ASSOCD:term->(term#term)list->term->term)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty':type))
                     (ilist:(term#term)list)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))))) [8]
  proof
    let x be (char)list;
    let ty be type;
    let t be term;
    (!(u:(char)list) (uty:type) (ilist:(term#term)list).
         (VFREE_IN:term->term->bool)
         ((Var:(char)list->type->term) (u:(char)list) (uty:type))
         ((VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
         (t:term)) =
         (?(y:(char)list) (ty:type).
              (VFREE_IN:term->term->bool)
              ((Var:(char)list->type->term) (y:(char)list) (ty:type))
              (t:term) /\
              (VFREE_IN:term->term->bool)
              ((Var:(char)list->type->term) (u:(char)list) (uty:type))
              ((REV_ASSOCD:term->(term#term)list->term->term)
               ((Var:(char)list->type->term) (y:(char)list) (ty:type))
               (ilist:(term#term)list)
              ((Var:(char)list->type->term) (y:(char)list) (ty:type)))))
    ==> (!(u:(char)list) (uty:type) (ilist:(term#term)list).
             (VFREE_IN:term->term->bool)
             ((Var:(char)list->type->term) (u:(char)list) (uty:type))
             (let (ilist':(term#term)list) =
                  (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                  (\((s':term),(s:term)).
                       ~((s:term) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type)))
                  (ilist:(term#term)list) in
              let (t':term) =
                  (VSUBST:(term#term)list->term->term)
                  (ilist':(term#term)list)
                  (t:term) in
              if (EX:(term#term->bool)->(term#term)list->bool)
                 (\((s':term),(s:term)).
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (x:(char)list)
                      (ty:type))
                      (s':term) /\
                      (VFREE_IN:term->term->bool) (s:term) (t:term))
                 (ilist':(term#term)list)
              then let (z:(char)list) =
                       (VARIANT:term->(char)list->type->(char)list)
                       (t':term)
                       (x:(char)list)
                       (ty:type) in
                   let (ilist'':(term#term)list) =
                       (CONS:term#term->(term#term)list->(term#term)list)
                       ((Var:(char)list->type->term) (z:(char)list)
                        (ty:type),
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                       (ilist':(term#term)list) in
                   (Abs:(char)list->type->term->term) (z:(char)list)
                   (ty:type)
                   ((VSUBST:(term#term)list->term->term)
                    (ilist'':(term#term)list)
                   (t:term))
              else (Abs:(char)list->type->term->term) (x:(char)list)
                   (ty:type)
                   (t':term)) =
             (?(y:(char)list) (ty':type).
                  (~((Var:(char)list->type->term) (x:(char)list)
                     (ty:type) =
                     (Var:(char)list->type->term) (y:(char)list)
                     (ty':type)) /\
                   (VFREE_IN:term->term->bool)
                   ((Var:(char)list->type->term) (y:(char)list)
                   (ty':type))
                   (t:term)) /\
                  (VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (u:(char)list)
                  (uty:type))
                  ((REV_ASSOCD:term->(term#term)list->term->term)
                   ((Var:(char)list->type->term) (y:(char)list)
                   (ty':type))
                   (ilist:(term#term)list)
                  ((Var:(char)list->type->term) (y:(char)list)
                  (ty':type))))) [9]
    proof
      assume !(u:(char)list) (uty:type) (ilist:(term#term)list).
                 (VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (u:(char)list)
                 (uty:type))
                 ((VSUBST:(term#term)list->term->term)
                  (ilist:(term#term)list)
                 (t:term)) =
                 (?(y:(char)list) (ty:type).
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty:type))
                      (t:term) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (u:(char)list)
                      (uty:type))
                      ((REV_ASSOCD:term->(term#term)list->term->term)
                       ((Var:(char)list->type->term) (y:(char)list)
                       (ty:type))
                       (ilist:(term#term)list)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty:type)))) [10];
      !(u:(char)list) (uty:type) (ilist:(term#term)list).
          (VFREE_IN:term->term->bool)
          ((Var:(char)list->type->term) (u:(char)list) (uty:type))
          (let (ilist':(term#term)list) =
               (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
               (\((s':term),(s:term)).
                    ~((s:term) =
                      (Var:(char)list->type->term) (x:(char)list)
                      (ty:type)))
               (ilist:(term#term)list) in
           let (t':term) =
               (VSUBST:(term#term)list->term->term)
               (ilist':(term#term)list)
               (t:term) in
           if (EX:(term#term->bool)->(term#term)list->bool)
              (\((s':term),(s:term)).
                   (VFREE_IN:term->term->bool)
                   ((Var:(char)list->type->term) (x:(char)list)
                   (ty:type))
                   (s':term) /\
                   (VFREE_IN:term->term->bool) (s:term) (t:term))
              (ilist':(term#term)list)
           then let (z:(char)list) =
                    (VARIANT:term->(char)list->type->(char)list)
                    (t':term)
                    (x:(char)list)
                    (ty:type) in
                let (ilist'':(term#term)list) =
                    (CONS:term#term->(term#term)list->(term#term)list)
                    ((Var:(char)list->type->term) (z:(char)list)
                     (ty:type),
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type))
                    (ilist':(term#term)list) in
                (Abs:(char)list->type->term->term) (z:(char)list)
                (ty:type)
                ((VSUBST:(term#term)list->term->term)
                 (ilist'':(term#term)list)
                (t:term))
           else (Abs:(char)list->type->term->term) (x:(char)list)
                (ty:type)
                (t':term)) =
          (?(y:(char)list) (ty':type).
               (~((Var:(char)list->type->term) (x:(char)list) (ty:type) =
                  (Var:(char)list->type->term) (y:(char)list)
                  (ty':type)) /\
                (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (y:(char)list)
                (ty':type))
                (t:term)) /\
               (VFREE_IN:term->term->bool)
               ((Var:(char)list->type->term) (u:(char)list) (uty:type))
               ((REV_ASSOCD:term->(term#term)list->term->term)
                ((Var:(char)list->type->term) (y:(char)list)
                (ty':type))
                (ilist:(term#term)list)
               ((Var:(char)list->type->term) (y:(char)list) (ty':type)))) [11]
      proof
        let u be (char)list;
        let uty be type;
        let ilist be (term#term)list;
        !(ilist':(term#term)list).
            (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
            (\((s':term),(s:term)).
                 ~((s:term) =
                   (Var:(char)list->type->term) (x:(char)list)
                   (ty:type)))
            (ilist:(term#term)list) =
            (ilist':(term#term)list)
            ==> (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (u:(char)list)
                (uty:type))
                (let (t':term) =
                     (VSUBST:(term#term)list->term->term)
                     (ilist':(term#term)list)
                     (t:term) in
                 if (EX:(term#term->bool)->(term#term)list->bool)
                    (\((s':term),(s:term)).
                         (VFREE_IN:term->term->bool)
                         ((Var:(char)list->type->term) (x:(char)list)
                         (ty:type))
                         (s':term) /\
                         (VFREE_IN:term->term->bool) (s:term) (t:term))
                    (ilist':(term#term)list)
                 then let (z:(char)list) =
                          (VARIANT:term->(char)list->type->(char)list)
                          (t':term)
                          (x:(char)list)
                          (ty:type) in
                      let (ilist'':(term#term)list) =
                          (CONS:term#term->(term#term)list->(term#term)list)
                          ((Var:(char)list->type->term) (z:(char)list)
                           (ty:type),
                           (Var:(char)list->type->term) (x:(char)list)
                           (ty:type))
                          (ilist':(term#term)list) in
                      (Abs:(char)list->type->term->term) (z:(char)list)
                      (ty:type)
                      ((VSUBST:(term#term)list->term->term)
                       (ilist'':(term#term)list)
                      (t:term))
                 else (Abs:(char)list->type->term->term) (x:(char)list)
                      (ty:type)
                      (t':term)) =
                (?(y:(char)list) (ty':type).
                     (~((Var:(char)list->type->term) (x:(char)list)
                        (ty:type) =
                        (Var:(char)list->type->term) (y:(char)list)
                        (ty':type)) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (t:term)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (u:(char)list)
                     (uty:type))
                     ((REV_ASSOCD:term->(term#term)list->term->term)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (ilist:(term#term)list)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty':type)))) [12]
        proof
          let ilist' be (term#term)list;
          assume (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                 (\((s':term),(s:term)).
                      ~((s:term) =
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type)))
                 (ilist:(term#term)list) =
                 (ilist':(term#term)list) [13];
          !(t':term).
              (VSUBST:(term#term)list->term->term)
              (ilist':(term#term)list)
              (t:term) =
              (t':term)
              ==> (VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (u:(char)list)
                  (uty:type))
                  (if (EX:(term#term->bool)->(term#term)list->bool)
                      (\((s':term),(s:term)).
                           (VFREE_IN:term->term->bool)
                           ((Var:(char)list->type->term) (x:(char)list)
                           (ty:type))
                           (s':term) /\
                           (VFREE_IN:term->term->bool) (s:term)
                           (t:term))
                      (ilist':(term#term)list)
                   then let (z:(char)list) =
                            (VARIANT:term->(char)list->type->(char)list)
                            (t':term)
                            (x:(char)list)
                            (ty:type) in
                        let (ilist'':(term#term)list) =
                            (CONS:term#term->(term#term)list->(term#term)list)
                            ((Var:(char)list->type->term)
                             (z:(char)list)
                             (ty:type),
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type))
                            (ilist':(term#term)list) in
                        (Abs:(char)list->type->term->term)
                        (z:(char)list)
                        (ty:type)
                        ((VSUBST:(term#term)list->term->term)
                         (ilist'':(term#term)list)
                        (t:term))
                   else (Abs:(char)list->type->term->term)
                        (x:(char)list)
                        (ty:type)
                        (t':term)) =
                  (?(y:(char)list) (ty':type).
                       (~((Var:(char)list->type->term) (x:(char)list)
                          (ty:type) =
                          (Var:(char)list->type->term) (y:(char)list)
                          (ty':type)) /\
                        (VFREE_IN:term->term->bool)
                        ((Var:(char)list->type->term) (y:(char)list)
                        (ty':type))
                        (t:term)) /\
                       (VFREE_IN:term->term->bool)
                       ((Var:(char)list->type->term) (u:(char)list)
                       (uty:type))
                       ((REV_ASSOCD:term->(term#term)list->term->term)
                        ((Var:(char)list->type->term) (y:(char)list)
                        (ty':type))
                        (ilist:(term#term)list)
                       ((Var:(char)list->type->term) (y:(char)list)
                       (ty':type)))) [14]
          proof
            let t' be term;
            assume (VSUBST:(term#term)list->term->term)
                   (ilist':(term#term)list)
                   (t:term) =
                   (t':term) [15];
            (EX:(term#term->bool)->(term#term)list->bool)
            (\((s':term),(s:term)).
                 (VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (x:(char)list)
                 (ty:type))
                 (s':term) /\
                 (VFREE_IN:term->term->bool) (s:term) (t:term))
            (ilist':(term#term)list)
            ==> (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (u:(char)list)
                (uty:type))
                (let (z:(char)list) =
                     (VARIANT:term->(char)list->type->(char)list)
                     (t':term)
                     (x:(char)list)
                     (ty:type) in
                 let (ilist'':(term#term)list) =
                     (CONS:term#term->(term#term)list->(term#term)list)
                     ((Var:(char)list->type->term) (z:(char)list)
                      (ty:type),
                      (Var:(char)list->type->term) (x:(char)list)
                      (ty:type))
                     (ilist':(term#term)list) in
                 (Abs:(char)list->type->term->term) (z:(char)list)
                 (ty:type)
                 ((VSUBST:(term#term)list->term->term)
                  (ilist'':(term#term)list)
                 (t:term))) =
                (?(y:(char)list) (ty':type).
                     (~((Var:(char)list->type->term) (x:(char)list)
                        (ty:type) =
                        (Var:(char)list->type->term) (y:(char)list)
                        (ty':type)) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (t:term)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (u:(char)list)
                     (uty:type))
                     ((REV_ASSOCD:term->(term#term)list->term->term)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (ilist:(term#term)list)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty':type)))) [16]
            proof
              assume (EX:(term#term->bool)->(term#term)list->bool)
                     (\((s':term),(s:term)).
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (x:(char)list)
                          (ty:type))
                          (s':term) /\
                          (VFREE_IN:term->term->bool) (s:term) (t:term))
                     (ilist':(term#term)list) [17];
              !(z:(char)list) (ilist'':(term#term)list).
                  (CONS:term#term->(term#term)list->(term#term)list)
                  ((Var:(char)list->type->term) (z:(char)list)
                   (ty:type),
                   (Var:(char)list->type->term) (x:(char)list)
                   (ty:type))
                  (ilist':(term#term)list) =
                  (ilist'':(term#term)list)
                  ==> (VARIANT:term->(char)list->type->(char)list)
                      (t':term)
                      (x:(char)list)
                      (ty:type) =
                      (z:(char)list)
                  ==> (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (u:(char)list)
                      (uty:type))
                      ((Abs:(char)list->type->term->term)
                       (z:(char)list)
                       (ty:type)
                      ((VSUBST:(term#term)list->term->term)
                       (ilist'':(term#term)list)
                      (t:term))) =
                      (?(y:(char)list) (ty':type).
                           (~((Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type) =
                              (Var:(char)list->type->term)
                              (y:(char)list)
                              (ty':type)) /\
                            (VFREE_IN:term->term->bool)
                            ((Var:(char)list->type->term)
                             (y:(char)list)
                            (ty':type))
                            (t:term)) /\
                           (VFREE_IN:term->term->bool)
                           ((Var:(char)list->type->term) (u:(char)list)
                           (uty:type))
                           ((REV_ASSOCD:term->(term#term)list->term->term)
                            ((Var:(char)list->type->term)
                             (y:(char)list)
                            (ty':type))
                            (ilist:(term#term)list)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type)))) [18]
              proof
                let z be (char)list;
                let ilist'' be (term#term)list;
                assume (CONS:term#term->(term#term)list->(term#term)list)
                       ((Var:(char)list->type->term) (z:(char)list)
                        (ty:type),
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                       (ilist':(term#term)list) =
                       (ilist'':(term#term)list) [19];
                assume (VARIANT:term->(char)list->type->(char)list)
                       (t':term)
                       (x:(char)list)
                       (ty:type) =
                       (z:(char)list) [20];
                ~(?(y:(char)list) (ty':type).
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (t:term) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (z:(char)list)
                      (ty:type))
                      (if ~((Var:(char)list->type->term) (y:(char)list)
                            (ty':type) =
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type))
                       then (REV_ASSOCD:term->(term#term)list->term->term)
                            ((Var:(char)list->type->term)
                             (y:(char)list)
                            (ty':type))
                            (ilist:(term#term)list)
                            ((Var:(char)list->type->term)
                             (y:(char)list)
                            (ty':type))
                       else (Var:(char)list->type->term) (y:(char)list)
                            (ty':type)))
                ==> ~(?(y:(char)list) (ty':type).
                          (~((Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type) =
                             (Var:(char)list->type->term)
                             (y:(char)list)
                             (ty':type)) /\
                           (VFREE_IN:term->term->bool)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))
                           (t:term)) /\
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (z:(char)list)
                          (ty:type))
                          ((REV_ASSOCD:term->(term#term)list->term->term)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))
                           (ilist:(term#term)list)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type)))) [21]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC []),10,13,15,17,20,19;
                ~(?(y:(char)list) (ty':type).
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (t:term) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (z:(char)list)
                      (ty:type))
                      ((REV_ASSOCD:term->(term#term)list->term->term)
                       ((Var:(char)list->type->term) (y:(char)list)
                       (ty':type))
                       ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                        (\((s':term),(s:term)).
                             ~((s:term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type)))
                       (ilist:(term#term)list))
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))))
                ==> ~(?(y:(char)list) (ty':type).
                          (~((Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type) =
                             (Var:(char)list->type->term)
                             (y:(char)list)
                             (ty':type)) /\
                           (VFREE_IN:term->term->bool)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))
                           (t:term)) /\
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (z:(char)list)
                          (ty:type))
                          ((REV_ASSOCD:term->(term#term)list->term->term)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))
                           (ilist:(term#term)list)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type)))) [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REV_ASSOCD_FILTER]),10,13,15,17,20,19,21;
                ~(?(y:(char)list) (ty':type).
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (t:term) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (z:(char)list)
                      (ty:type))
                      ((REV_ASSOCD:term->(term#term)list->term->term)
                       ((Var:(char)list->type->term) (y:(char)list)
                       (ty':type))
                       (ilist':(term#term)list)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))))
                ==> ~(?(y:(char)list) (ty':type).
                          (~((Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type) =
                             (Var:(char)list->type->term)
                             (y:(char)list)
                             (ty':type)) /\
                           (VFREE_IN:term->term->bool)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))
                           (t:term)) /\
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (z:(char)list)
                          (ty:type))
                          ((REV_ASSOCD:term->(term#term)list->term->term)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))
                           (ilist:(term#term)list)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type)))) [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "ilist'"),10,13,15,17,20,19,22;
                ~(VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term)
                  ((VARIANT:term->(char)list->type->(char)list)
                   ((VSUBST:(term#term)list->term->term)
                    (ilist':(term#term)list)
                   (t:term))
                   (x:(char)list)
                  (ty:type))
                 (ty:type))
                 ((VSUBST:(term#term)list->term->term)
                  (ilist':(term#term)list)
                 (t:term))
                ==> ~(?(y:(char)list) (ty':type).
                          (~((Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type) =
                             (Var:(char)list->type->term)
                             (y:(char)list)
                             (ty':type)) /\
                           (VFREE_IN:term->term->bool)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))
                           (t:term)) /\
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (z:(char)list)
                          (ty:type))
                          ((REV_ASSOCD:term->(term#term)list->term->term)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))
                           (ilist:(term#term)list)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type)))) [24]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,13,15,17,20,19,23;
                ~(?(y:(char)list) (ty':type).
                      (~((Var:(char)list->type->term) (x:(char)list)
                         (ty:type) =
                         (Var:(char)list->type->term) (y:(char)list)
                         (ty':type)) /\
                       (VFREE_IN:term->term->bool)
                       ((Var:(char)list->type->term) (y:(char)list)
                       (ty':type))
                       (t:term)) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (z:(char)list)
                      (ty:type))
                      ((REV_ASSOCD:term->(term#term)list->term->term)
                       ((Var:(char)list->type->term) (y:(char)list)
                       (ty':type))
                       (ilist:(term#term)list)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type)))) [25] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "VSUBST ilist' t";
     parse_term "x:string";
     parse_term "ty:type"] VARIANT)),10,13,15,17,20,19,24;
                ~(?(y:(char)list) (ty':type).
                      ~(~((Var:(char)list->type->term) (x:(char)list)
                          (ty:type) =
                          (Var:(char)list->type->term) (y:(char)list)
                          (ty':type))
                        ==> ~(VFREE_IN:term->term->bool)
                             ((Var:(char)list->type->term)
                              (y:(char)list)
                             (ty':type))
                             (t:term)) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (z:(char)list)
                      (ty:type))
                      ((REV_ASSOCD:term->(term#term)list->term->term)
                       ((Var:(char)list->type->term) (y:(char)list)
                       (ty':type))
                       (ilist:(term#term)list)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type)))) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),10,13,15,17,20,19,25;
                (z:(char)list) = (u:(char)list) /\
                (ty:type) = (uty:type)
                ==> ~(?(y:(char)list) (ty':type).
                          ~(~((Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type) =
                              (Var:(char)list->type->term)
                              (y:(char)list)
                              (ty':type))
                            ==> ~(VFREE_IN:term->term->bool)
                                 ((Var:(char)list->type->term)
                                  (y:(char)list)
                                 (ty':type))
                                 (t:term)) /\
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (u:(char)list)
                          (uty:type))
                          ((REV_ASSOCD:term->(term#term)list->term->term)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))
                           (ilist:(term#term)list)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type)))) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN ((o) SUBST_ALL_TAC SYM))),10,13,15,17,20,19,26;
                (Var:(char)list->type->term) (z:(char)list) (ty:type) =
                (Var:(char)list->type->term) (u:(char)list) (uty:type)
                ==> ~(?(y:(char)list) (ty':type).
                          ~(~((Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type) =
                              (Var:(char)list->type->term)
                              (y:(char)list)
                              (ty':type))
                            ==> ~(VFREE_IN:term->term->bool)
                                 ((Var:(char)list->type->term)
                                  (y:(char)list)
                                 (ty':type))
                                 (t:term)) /\
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (u:(char)list)
                          (uty:type))
                          ((REV_ASSOCD:term->(term#term)list->term->term)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))
                           (ilist:(term#term)list)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type)))) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [term_INJ]),10,13,15,17,20,19,27;
                ((Var:(char)list->type->term) (z:(char)list) (ty:type) =
                 (Var:(char)list->type->term) (u:(char)list) (uty:type)
                 ==> ~(?(y:(char)list) (ty':type).
                           ~(~((Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type) =
                               (Var:(char)list->type->term)
                               (y:(char)list)
                               (ty':type))
                             ==> ~(VFREE_IN:term->term->bool)
                                  ((Var:(char)list->type->term)
                                   (y:(char)list)
                                  (ty':type))
                                  (t:term)) /\
                           (VFREE_IN:term->term->bool)
                           ((Var:(char)list->type->term) (u:(char)list)
                           (uty:type))
                           ((REV_ASSOCD:term->(term#term)list->term->term)
                            ((Var:(char)list->type->term)
                             (y:(char)list)
                            (ty':type))
                            (ilist:(term#term)list)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))))) /\
                (~((Var:(char)list->type->term) (z:(char)list)
                   (ty:type) =
                   (Var:(char)list->type->term) (u:(char)list)
                   (uty:type))
                 ==> (?(y:(char)list) (ty':type).
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type))
                          (t:term) /\
                          ~((Var:(char)list->type->term) (x:(char)list)
                            (ty:type) =
                            (Var:(char)list->type->term) (y:(char)list)
                            (ty':type)) /\
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (u:(char)list)
                          (uty:type))
                          ((REV_ASSOCD:term->(term#term)list->term->term)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))
                           (ilist:(term#term)list)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type)))) =
                     (?(y:(char)list) (ty':type).
                          ~(~((Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type) =
                              (Var:(char)list->type->term)
                              (y:(char)list)
                              (ty':type))
                            ==> ~(VFREE_IN:term->term->bool)
                                 ((Var:(char)list->type->term)
                                  (y:(char)list)
                                 (ty':type))
                                 (t:term)) /\
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (u:(char)list)
                          (uty:type))
                          ((REV_ASSOCD:term->(term#term)list->term->term)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))
                           (ilist:(term#term)list)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type))))) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (thenl_ CONJ_TAC [ALL_TAC; MESON_TAC []]),10,13,15,17,20,19,28;
                ~(~((Var:(char)list->type->term) (z:(char)list)
                    (ty:type) =
                    (Var:(char)list->type->term) (u:(char)list)
                    (uty:type))
                  ==> ~(?(y:(char)list) (ty':type).
                            (VFREE_IN:term->term->bool)
                            ((Var:(char)list->type->term)
                             (y:(char)list)
                            (ty':type))
                            (t:term) /\
                            ~((Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type) =
                              (Var:(char)list->type->term)
                              (y:(char)list)
                              (ty':type)) /\
                            (VFREE_IN:term->term->bool)
                            ((Var:(char)list->type->term)
                             (u:(char)list)
                            (uty:type))
                            ((REV_ASSOCD:term->(term#term)list->term->term)
                             ((Var:(char)list->type->term)
                              (y:(char)list)
                             (ty':type))
                             (ilist:(term#term)list)
                            ((Var:(char)list->type->term)
                             (y:(char)list)
                            (ty':type))))) =
                (?(y:(char)list) (ty':type).
                     ~(~((Var:(char)list->type->term) (x:(char)list)
                         (ty:type) =
                         (Var:(char)list->type->term) (y:(char)list)
                         (ty':type))
                       ==> ~(VFREE_IN:term->term->bool)
                            ((Var:(char)list->type->term)
                             (y:(char)list)
                            (ty':type))
                            (t:term)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (u:(char)list)
                     (uty:type))
                     ((REV_ASSOCD:term->(term#term)list->term->term)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (ilist:(term#term)list)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty':type)))) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term "(a ==> ~c) /\\ (~a ==> (b <=> c)) ==> (~(~a ==> ~b) <=> c)"))),10,13,15,17,20,19,29;
                ~(~((Var:(char)list->type->term) (z:(char)list)
                    (ty:type) =
                    (Var:(char)list->type->term) (u:(char)list)
                    (uty:type))
                  ==> ~(?(y:(char)list) (ty':type).
                            (VFREE_IN:term->term->bool)
                            ((Var:(char)list->type->term)
                             (y:(char)list)
                            (ty':type))
                            (t:term) /\
                            (if (Var:(char)list->type->term)
                                (x:(char)list)
                                (ty:type) =
                                (Var:(char)list->type->term)
                                (y:(char)list)
                                (ty':type)
                             then (Var:(char)list->type->term)
                                  (z:(char)list)
                                  (ty:type) =
                                  (Var:(char)list->type->term)
                                  (u:(char)list)
                                  (uty:type)
                             else (VFREE_IN:term->term->bool)
                                  ((Var:(char)list->type->term)
                                   (u:(char)list)
                                  (uty:type))
                                  ((REV_ASSOCD:term->(term#term)list->term->term)
                                   ((Var:(char)list->type->term)
                                    (y:(char)list)
                                   (ty':type))
                                   (ilist:(term#term)list)
                                  ((Var:(char)list->type->term)
                                   (y:(char)list)
                                  (ty':type)))))) =
                (?(y:(char)list) (ty':type).
                     ~(~((Var:(char)list->type->term) (x:(char)list)
                         (ty:type) =
                         (Var:(char)list->type->term) (y:(char)list)
                         (ty':type))
                       ==> ~(VFREE_IN:term->term->bool)
                            ((Var:(char)list->type->term)
                             (y:(char)list)
                            (ty':type))
                            (t:term)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (u:(char)list)
                     (uty:type))
                     ((REV_ASSOCD:term->(term#term)list->term->term)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (ilist:(term#term)list)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty':type)))) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [TAUT (parse_term "(if b then F else c) <=> ~b /\\ c")]),10,13,15,17,20,19,30;
                (~((Var:(char)list->type->term) (z:(char)list)
                   (ty:type) =
                   (Var:(char)list->type->term) (u:(char)list)
                   (uty:type)) /\
                 (?(y:(char)list) (ty':type).
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (t:term) /\
                      (if (Var:(char)list->type->term) (x:(char)list)
                          (ty:type) =
                          (Var:(char)list->type->term) (y:(char)list)
                          (ty':type)
                       then (Var:(char)list->type->term) (z:(char)list)
                            (ty:type) =
                            (Var:(char)list->type->term) (u:(char)list)
                            (uty:type)
                       else (VFREE_IN:term->term->bool)
                            ((Var:(char)list->type->term)
                             (u:(char)list)
                            (uty:type))
                            ((REV_ASSOCD:term->(term#term)list->term->term)
                             ((Var:(char)list->type->term)
                              (y:(char)list)
                             (ty':type))
                             (ilist:(term#term)list)
                            ((Var:(char)list->type->term)
                             (y:(char)list)
                            (ty':type)))))) =
                (?(y:(char)list) (ty':type).
                     (~((Var:(char)list->type->term) (x:(char)list)
                        (ty:type) =
                        (Var:(char)list->type->term) (y:(char)list)
                        (ty':type)) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (t:term)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (u:(char)list)
                     (uty:type))
                     ((REV_ASSOCD:term->(term#term)list->term->term)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (ilist:(term#term)list)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty':type)))) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "~a /\\ b <=> ~(~a ==> ~b)")]),10,13,15,17,20,19,31;
                (~((Var:(char)list->type->term) (z:(char)list)
                   (ty:type) =
                   (Var:(char)list->type->term) (u:(char)list)
                   (uty:type)) /\
                 (?(y:(char)list) (ty':type).
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (t:term) /\
                      (if (Var:(char)list->type->term) (x:(char)list)
                          (ty:type) =
                          (Var:(char)list->type->term) (y:(char)list)
                          (ty':type)
                       then (VFREE_IN:term->term->bool)
                            ((Var:(char)list->type->term)
                             (u:(char)list)
                            (uty:type))
                            ((Var:(char)list->type->term)
                             (z:(char)list)
                            (ty:type))
                       else (VFREE_IN:term->term->bool)
                            ((Var:(char)list->type->term)
                             (u:(char)list)
                            (uty:type))
                            ((REV_ASSOCD:term->(term#term)list->term->term)
                             ((Var:(char)list->type->term)
                              (y:(char)list)
                             (ty':type))
                             (ilist:(term#term)list)
                            ((Var:(char)list->type->term)
                             (y:(char)list)
                            (ty':type)))))) =
                (?(y:(char)list) (ty':type).
                     (~((Var:(char)list->type->term) (x:(char)list)
                        (ty:type) =
                        (Var:(char)list->type->term) (y:(char)list)
                        (ty':type)) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (t:term)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (u:(char)list)
                     (uty:type))
                     ((REV_ASSOCD:term->(term#term)list->term->term)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (ilist:(term#term)list)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty':type)))) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VFREE_IN]),10,13,15,17,20,19,32;
                (~((Var:(char)list->type->term) (z:(char)list)
                   (ty:type) =
                   (Var:(char)list->type->term) (u:(char)list)
                   (uty:type)) /\
                 (?(y:(char)list) (ty':type).
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (t:term) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (u:(char)list)
                      (uty:type))
                      (if (Var:(char)list->type->term) (x:(char)list)
                          (ty:type) =
                          (Var:(char)list->type->term) (y:(char)list)
                          (ty':type)
                       then (Var:(char)list->type->term) (z:(char)list)
                            (ty:type)
                       else (REV_ASSOCD:term->(term#term)list->term->term)
                            ((Var:(char)list->type->term)
                             (y:(char)list)
                            (ty':type))
                            (ilist:(term#term)list)
                            ((Var:(char)list->type->term)
                             (y:(char)list)
                            (ty':type))))) =
                (?(y:(char)list) (ty':type).
                     (~((Var:(char)list->type->term) (x:(char)list)
                        (ty:type) =
                        (Var:(char)list->type->term) (y:(char)list)
                        (ty':type)) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (t:term)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (u:(char)list)
                     (uty:type))
                     ((REV_ASSOCD:term->(term#term)list->term->term)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (ilist:(term#term)list)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty':type)))) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),10,13,15,17,20,19,33;
                (~((Var:(char)list->type->term) (z:(char)list)
                   (ty:type) =
                   (Var:(char)list->type->term) (u:(char)list)
                   (uty:type)) /\
                 (?(y:(char)list) (ty':type).
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (t:term) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (u:(char)list)
                      (uty:type))
                      ((REV_ASSOCD:term->(term#term)list->term->term)
                       ((Var:(char)list->type->term) (y:(char)list)
                       (ty':type))
                       ((CONS:term#term->(term#term)list->(term#term)list)
                        ((Var:(char)list->type->term) (z:(char)list)
                         (ty:type),
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type))
                       ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                        (\((s':term),(s:term)).
                             ~((s:term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type)))
                       (ilist:(term#term)list)))
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))))) =
                (?(y:(char)list) (ty':type).
                     (~((Var:(char)list->type->term) (x:(char)list)
                        (ty:type) =
                        (Var:(char)list->type->term) (y:(char)list)
                        (ty':type)) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (t:term)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (u:(char)list)
                     (uty:type))
                     ((REV_ASSOCD:term->(term#term)list->term->term)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (ilist:(term#term)list)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty':type)))) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REV_ASSOCD; REV_ASSOCD_FILTER]),10,13,15,17,20,19,34;
                (~((Var:(char)list->type->term) (z:(char)list)
                   (ty:type) =
                   (Var:(char)list->type->term) (u:(char)list)
                   (uty:type)) /\
                 (?(y:(char)list) (ty:type).
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty:type))
                      (t:term) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (u:(char)list)
                      (uty:type))
                      ((REV_ASSOCD:term->(term#term)list->term->term)
                       ((Var:(char)list->type->term) (y:(char)list)
                       (ty:type))
                       (ilist'':(term#term)list)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty:type))))) =
                (?(y:(char)list) (ty':type).
                     (~((Var:(char)list->type->term) (x:(char)list)
                        (ty:type) =
                        (Var:(char)list->type->term) (y:(char)list)
                        (ty':type)) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (t:term)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (u:(char)list)
                     (uty:type))
                     ((REV_ASSOCD:term->(term#term)list->term->term)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (ilist:(term#term)list)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty':type)))) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["ilist''"; "ilist'"]),10,13,15,17,20,19,35;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VFREE_IN]),10,13,15,17,20,19,36;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT LET_TAC),10,13,15,17,18;
            ~(EX:(term#term->bool)->(term#term)list->bool)
             (\((s':term),(s:term)).
                  (VFREE_IN:term->term->bool)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (s':term) /\
                  (VFREE_IN:term->term->bool) (s:term) (t:term))
             (ilist':(term#term)list)
            ==> (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (u:(char)list)
                (uty:type))
                ((Abs:(char)list->type->term->term) (x:(char)list)
                 (ty:type)
                (t':term)) =
                (?(y:(char)list) (ty':type).
                     (~((Var:(char)list->type->term) (x:(char)list)
                        (ty:type) =
                        (Var:(char)list->type->term) (y:(char)list)
                        (ty':type)) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (t:term)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (u:(char)list)
                     (uty:type))
                     ((REV_ASSOCD:term->(term#term)list->term->term)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty':type))
                      (ilist:(term#term)list)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty':type)))) [37]
            proof
              assume ~(EX:(term#term->bool)->(term#term)list->bool)
                      (\((s':term),(s:term)).
                           (VFREE_IN:term->term->bool)
                           ((Var:(char)list->type->term) (x:(char)list)
                           (ty:type))
                           (s':term) /\
                           (VFREE_IN:term->term->bool) (s:term)
                           (t:term))
                      (ilist':(term#term)list) [38];
              ~(?(y:(char)list) (ty':type).
                    (~((Var:(char)list->type->term) (x:(char)list)
                       (ty:type) =
                       (Var:(char)list->type->term) (y:(char)list)
                       (ty':type)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty':type))
                     (t:term)) /\
                    (Var:(char)list->type->term) (y:(char)list)
                    (ty':type) =
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type)) /\
              (!(p1:term) (p2:term) (a1:(term#term)list).
                   ((ALL:(term#term->bool)->(term#term)list->bool)
                    (\(x':term#term).
                         ~(\((s':term),(s:term)).
                               (VFREE_IN:term->term->bool)
                               ((Var:(char)list->type->term)
                                (x:(char)list)
                               (ty:type))
                               (s':term) /\
                               (VFREE_IN:term->term->bool) (s:term)
                               (t:term))
                          (x':term#term))
                    ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                     (\((s':term),(s:term)).
                          ~((s:term) =
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type)))
                    (a1:(term#term)list))
                    ==> ~(?(y:(char)list) (ty':type).
                              (~((Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type) =
                                 (Var:(char)list->type->term)
                                 (y:(char)list)
                                 (ty':type)) /\
                               (VFREE_IN:term->term->bool)
                               ((Var:(char)list->type->term)
                                (y:(char)list)
                               (ty':type))
                               (t:term)) /\
                              (VFREE_IN:term->term->bool)
                              ((Var:(char)list->type->term)
                               (x:(char)list)
                              (ty:type))
                              ((REV_ASSOCD:term->(term#term)list->term->term)
                               ((Var:(char)list->type->term)
                                (y:(char)list)
                               (ty':type))
                               (a1:(term#term)list)
                              ((Var:(char)list->type->term)
                               (y:(char)list)
                              (ty':type)))))
                   ==> (if ~((p2:term) =
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type))
                        then ~((VFREE_IN:term->term->bool)
                               ((Var:(char)list->type->term)
                                (x:(char)list)
                               (ty:type))
                               (p1:term) /\
                               (VFREE_IN:term->term->bool) (p2:term)
                               (t:term)) /\
                             (ALL:(term#term->bool)->(term#term)list->bool)
                             (\(x':term#term).
                                  ~(\((s':term),(s:term)).
                                        (VFREE_IN:term->term->bool)
                                        ((Var:(char)list->type->term)
                                         (x:(char)list)
                                        (ty:type))
                                        (s':term) /\
                                        (VFREE_IN:term->term->bool)
                                        (s:term)
                                        (t:term))
                                   (x':term#term))
                             ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                              (\((s':term),(s:term)).
                                   ~((s:term) =
                                     (Var:(char)list->type->term)
                                     (x:(char)list)
                                     (ty:type)))
                             (a1:(term#term)list))
                        else (ALL:(term#term->bool)->(term#term)list->bool)
                             (\(x':term#term).
                                  ~(\((s':term),(s:term)).
                                        (VFREE_IN:term->term->bool)
                                        ((Var:(char)list->type->term)
                                         (x:(char)list)
                                        (ty:type))
                                        (s':term) /\
                                        (VFREE_IN:term->term->bool)
                                        (s:term)
                                        (t:term))
                                   (x':term#term))
                             ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                              (\((s':term),(s:term)).
                                   ~((s:term) =
                                     (Var:(char)list->type->term)
                                     (x:(char)list)
                                     (ty:type)))
                             (a1:(term#term)list)))
                   ==> ~(?(y:(char)list) (ty':type).
                             (~((Var:(char)list->type->term)
                                (x:(char)list)
                                (ty:type) =
                                (Var:(char)list->type->term)
                                (y:(char)list)
                                (ty':type)) /\
                              (VFREE_IN:term->term->bool)
                              ((Var:(char)list->type->term)
                               (y:(char)list)
                              (ty':type))
                              (t:term)) /\
                             (if (p2:term) =
                                 (Var:(char)list->type->term)
                                 (y:(char)list)
                                 (ty':type)
                              then (VFREE_IN:term->term->bool)
                                   ((Var:(char)list->type->term)
                                    (x:(char)list)
                                   (ty:type))
                                   (p1:term)
                              else (VFREE_IN:term->term->bool)
                                   ((Var:(char)list->type->term)
                                    (x:(char)list)
                                   (ty:type))
                                   ((REV_ASSOCD:term->(term#term)list->term->term)
                                    ((Var:(char)list->type->term)
                                     (y:(char)list)
                                    (ty':type))
                                    (a1:(term#term)list)
                                   ((Var:(char)list->type->term)
                                    (y:(char)list)
                                   (ty':type)))))) [39]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),10,13,15;
              ((ALL:(term#term->bool)->(term#term)list->bool)
               (\(x':term#term).
                    ~(\((s':term),(s:term)).
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (x:(char)list)
                          (ty:type))
                          (s':term) /\
                          (VFREE_IN:term->term->bool) (s:term) (t:term))
                     (x':term#term))
               []
               ==> ~(?(y:(char)list) (ty':type).
                         (~((Var:(char)list->type->term) (x:(char)list)
                            (ty:type) =
                            (Var:(char)list->type->term) (y:(char)list)
                            (ty':type)) /\
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type))
                          (t:term)) /\
                         (Var:(char)list->type->term) (y:(char)list)
                         (ty':type) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type))) /\
              (!(p1:term) (p2:term) (a1:(term#term)list).
                   ((ALL:(term#term->bool)->(term#term)list->bool)
                    (\(x':term#term).
                         ~(\((s':term),(s:term)).
                               (VFREE_IN:term->term->bool)
                               ((Var:(char)list->type->term)
                                (x:(char)list)
                               (ty:type))
                               (s':term) /\
                               (VFREE_IN:term->term->bool) (s:term)
                               (t:term))
                          (x':term#term))
                    ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                     (\((s':term),(s:term)).
                          ~((s:term) =
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type)))
                    (a1:(term#term)list))
                    ==> ~(?(y:(char)list) (ty':type).
                              (~((Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type) =
                                 (Var:(char)list->type->term)
                                 (y:(char)list)
                                 (ty':type)) /\
                               (VFREE_IN:term->term->bool)
                               ((Var:(char)list->type->term)
                                (y:(char)list)
                               (ty':type))
                               (t:term)) /\
                              (VFREE_IN:term->term->bool)
                              ((Var:(char)list->type->term)
                               (x:(char)list)
                              (ty:type))
                              ((REV_ASSOCD:term->(term#term)list->term->term)
                               ((Var:(char)list->type->term)
                                (y:(char)list)
                               (ty':type))
                               (a1:(term#term)list)
                              ((Var:(char)list->type->term)
                               (y:(char)list)
                              (ty':type)))))
                   ==> (if ~((p2:term) =
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type))
                        then (ALL:(term#term->bool)->(term#term)list->bool)
                             (\(x':term#term).
                                  ~(\((s':term),(s:term)).
                                        (VFREE_IN:term->term->bool)
                                        ((Var:(char)list->type->term)
                                         (x:(char)list)
                                        (ty:type))
                                        (s':term) /\
                                        (VFREE_IN:term->term->bool)
                                        (s:term)
                                        (t:term))
                                   (x':term#term))
                             ((CONS:term#term->(term#term)list->(term#term)list)
                              ((p1:term),(p2:term))
                             ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                              (\((s':term),(s:term)).
                                   ~((s:term) =
                                     (Var:(char)list->type->term)
                                     (x:(char)list)
                                     (ty:type)))
                             (a1:(term#term)list)))
                        else (ALL:(term#term->bool)->(term#term)list->bool)
                             (\(x':term#term).
                                  ~(\((s':term),(s:term)).
                                        (VFREE_IN:term->term->bool)
                                        ((Var:(char)list->type->term)
                                         (x:(char)list)
                                        (ty:type))
                                        (s':term) /\
                                        (VFREE_IN:term->term->bool)
                                        (s:term)
                                        (t:term))
                                   (x':term#term))
                             ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                              (\((s':term),(s:term)).
                                   ~((s:term) =
                                     (Var:(char)list->type->term)
                                     (x:(char)list)
                                     (ty:type)))
                             (a1:(term#term)list)))
                   ==> ~(?(y:(char)list) (ty':type).
                             (~((Var:(char)list->type->term)
                                (x:(char)list)
                                (ty:type) =
                                (Var:(char)list->type->term)
                                (y:(char)list)
                                (ty':type)) /\
                              (VFREE_IN:term->term->bool)
                              ((Var:(char)list->type->term)
                               (y:(char)list)
                              (ty':type))
                              (t:term)) /\
                             (if (p2:term) =
                                 (Var:(char)list->type->term)
                                 (y:(char)list)
                                 (ty':type)
                              then (VFREE_IN:term->term->bool)
                                   ((Var:(char)list->type->term)
                                    (x:(char)list)
                                   (ty:type))
                                   (p1:term)
                              else (VFREE_IN:term->term->bool)
                                   ((Var:(char)list->type->term)
                                    (x:(char)list)
                                   (ty:type))
                                   ((REV_ASSOCD:term->(term#term)list->term->term)
                                    ((Var:(char)list->type->term)
                                     (y:(char)list)
                                    (ty':type))
                                    (a1:(term#term)list)
                                   ((Var:(char)list->type->term)
                                    (y:(char)list)
                                   (ty':type)))))) [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ALL]),10,13,15,39;
              ((ALL:(term#term->bool)->(term#term)list->bool)
               (\(x':term#term).
                    ~(\((s':term),(s:term)).
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (x:(char)list)
                          (ty:type))
                          (s':term) /\
                          (VFREE_IN:term->term->bool) (s:term) (t:term))
                     (x':term#term))
               []
               ==> ~(?(y:(char)list) (ty':type).
                         (~((Var:(char)list->type->term) (x:(char)list)
                            (ty:type) =
                            (Var:(char)list->type->term) (y:(char)list)
                            (ty':type)) /\
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type))
                          (t:term)) /\
                         (Var:(char)list->type->term) (y:(char)list)
                         (ty':type) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type))) /\
              (!(p1:term) (p2:term) (a1:(term#term)list).
                   ((ALL:(term#term->bool)->(term#term)list->bool)
                    (\(x':term#term).
                         ~(\((s':term),(s:term)).
                               (VFREE_IN:term->term->bool)
                               ((Var:(char)list->type->term)
                                (x:(char)list)
                               (ty:type))
                               (s':term) /\
                               (VFREE_IN:term->term->bool) (s:term)
                               (t:term))
                          (x':term#term))
                    ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                     (\((s':term),(s:term)).
                          ~((s:term) =
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type)))
                    (a1:(term#term)list))
                    ==> ~(?(y:(char)list) (ty':type).
                              (~((Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type) =
                                 (Var:(char)list->type->term)
                                 (y:(char)list)
                                 (ty':type)) /\
                               (VFREE_IN:term->term->bool)
                               ((Var:(char)list->type->term)
                                (y:(char)list)
                               (ty':type))
                               (t:term)) /\
                              (VFREE_IN:term->term->bool)
                              ((Var:(char)list->type->term)
                               (x:(char)list)
                              (ty:type))
                              ((REV_ASSOCD:term->(term#term)list->term->term)
                               ((Var:(char)list->type->term)
                                (y:(char)list)
                               (ty':type))
                               (a1:(term#term)list)
                              ((Var:(char)list->type->term)
                               (y:(char)list)
                              (ty':type)))))
                   ==> (ALL:(term#term->bool)->(term#term)list->bool)
                       (\(x':term#term).
                            ~(\((s':term),(s:term)).
                                  (VFREE_IN:term->term->bool)
                                  ((Var:(char)list->type->term)
                                   (x:(char)list)
                                  (ty:type))
                                  (s':term) /\
                                  (VFREE_IN:term->term->bool) (s:term)
                                  (t:term))
                             (x':term#term))
                       (if ~((p2:term) =
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type))
                        then (CONS:term#term->(term#term)list->(term#term)list)
                             ((p1:term),(p2:term))
                             ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                              (\((s':term),(s:term)).
                                   ~((s:term) =
                                     (Var:(char)list->type->term)
                                     (x:(char)list)
                                     (ty:type)))
                             (a1:(term#term)list))
                        else (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                             (\((s':term),(s:term)).
                                  ~((s:term) =
                                    (Var:(char)list->type->term)
                                    (x:(char)list)
                                    (ty:type)))
                             (a1:(term#term)list))
                   ==> ~(?(y:(char)list) (ty':type).
                             (~((Var:(char)list->type->term)
                                (x:(char)list)
                                (ty:type) =
                                (Var:(char)list->type->term)
                                (y:(char)list)
                                (ty':type)) /\
                              (VFREE_IN:term->term->bool)
                              ((Var:(char)list->type->term)
                               (y:(char)list)
                              (ty':type))
                              (t:term)) /\
                             (VFREE_IN:term->term->bool)
                             ((Var:(char)list->type->term)
                              (x:(char)list)
                             (ty:type))
                             (if (p2:term) =
                                 (Var:(char)list->type->term)
                                 (y:(char)list)
                                 (ty':type)
                              then (p1:term)
                              else (REV_ASSOCD:term->(term#term)list->term->term)
                                   ((Var:(char)list->type->term)
                                    (y:(char)list)
                                   (ty':type))
                                   (a1:(term#term)list)
                                   ((Var:(char)list->type->term)
                                    (y:(char)list)
                                   (ty':type))))) [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),10,13,15,40;
              ((ALL:(term#term->bool)->(term#term)list->bool)
               (\(x':term#term).
                    ~(\((s':term),(s:term)).
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (x:(char)list)
                          (ty:type))
                          (s':term) /\
                          (VFREE_IN:term->term->bool) (s:term) (t:term))
                     (x':term#term))
               ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                (\((s':term),(s:term)).
                     ~((s:term) =
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type)))
               [])
               ==> ~(?(y:(char)list) (ty':type).
                         (~((Var:(char)list->type->term) (x:(char)list)
                            (ty:type) =
                            (Var:(char)list->type->term) (y:(char)list)
                            (ty':type)) /\
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type))
                          (t:term)) /\
                         (Var:(char)list->type->term) (y:(char)list)
                         (ty':type) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type))) /\
              (!(a0:term#term) (a1:(term#term)list).
                   ((ALL:(term#term->bool)->(term#term)list->bool)
                    (\(x':term#term).
                         ~(\((s':term),(s:term)).
                               (VFREE_IN:term->term->bool)
                               ((Var:(char)list->type->term)
                                (x:(char)list)
                               (ty:type))
                               (s':term) /\
                               (VFREE_IN:term->term->bool) (s:term)
                               (t:term))
                          (x':term#term))
                    ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                     (\((s':term),(s:term)).
                          ~((s:term) =
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type)))
                    (a1:(term#term)list))
                    ==> ~(?(y:(char)list) (ty':type).
                              (~((Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type) =
                                 (Var:(char)list->type->term)
                                 (y:(char)list)
                                 (ty':type)) /\
                               (VFREE_IN:term->term->bool)
                               ((Var:(char)list->type->term)
                                (y:(char)list)
                               (ty':type))
                               (t:term)) /\
                              (VFREE_IN:term->term->bool)
                              ((Var:(char)list->type->term)
                               (x:(char)list)
                              (ty:type))
                              ((REV_ASSOCD:term->(term#term)list->term->term)
                               ((Var:(char)list->type->term)
                                (y:(char)list)
                               (ty':type))
                               (a1:(term#term)list)
                              ((Var:(char)list->type->term)
                               (y:(char)list)
                              (ty':type)))))
                   ==> (ALL:(term#term->bool)->(term#term)list->bool)
                       (\(x':term#term).
                            ~(\((s':term),(s:term)).
                                  (VFREE_IN:term->term->bool)
                                  ((Var:(char)list->type->term)
                                   (x:(char)list)
                                  (ty:type))
                                  (s':term) /\
                                  (VFREE_IN:term->term->bool) (s:term)
                                  (t:term))
                             (x':term#term))
                       ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                        (\((s':term),(s:term)).
                             ~((s:term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type)))
                       ((CONS:term#term->(term#term)list->(term#term)list)
                        (a0:term#term)
                       (a1:(term#term)list)))
                   ==> ~(?(y:(char)list) (ty':type).
                             (~((Var:(char)list->type->term)
                                (x:(char)list)
                                (ty:type) =
                                (Var:(char)list->type->term)
                                (y:(char)list)
                                (ty':type)) /\
                              (VFREE_IN:term->term->bool)
                              ((Var:(char)list->type->term)
                               (y:(char)list)
                              (ty':type))
                              (t:term)) /\
                             (VFREE_IN:term->term->bool)
                             ((Var:(char)list->type->term)
                              (x:(char)list)
                             (ty:type))
                             ((REV_ASSOCD:term->(term#term)list->term->term)
                              ((Var:(char)list->type->term)
                               (y:(char)list)
                              (ty':type))
                              ((CONS:term#term->(term#term)list->(term#term)list)
                               (a0:term#term)
                              (a1:(term#term)list))
                             ((Var:(char)list->type->term)
                              (y:(char)list)
                             (ty':type))))) [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REV_ASSOCD; FILTER; FORALL_PAIR_THM]),10,13,15,41;
              ((ALL:(term#term->bool)->(term#term)list->bool)
               (\(x':term#term).
                    ~(\((s':term),(s:term)).
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (x:(char)list)
                          (ty:type))
                          (s':term) /\
                          (VFREE_IN:term->term->bool) (s:term) (t:term))
                     (x':term#term))
               ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                (\((s':term),(s:term)).
                     ~((s:term) =
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type)))
               [])
               ==> ~(?(y:(char)list) (ty':type).
                         (~((Var:(char)list->type->term) (x:(char)list)
                            (ty:type) =
                            (Var:(char)list->type->term) (y:(char)list)
                            (ty':type)) /\
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type))
                          (t:term)) /\
                         (VFREE_IN:term->term->bool)
                         ((Var:(char)list->type->term) (x:(char)list)
                         (ty:type))
                         ((REV_ASSOCD:term->(term#term)list->term->term)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type))
                          []
                         ((Var:(char)list->type->term) (y:(char)list)
                         (ty':type))))) /\
              (!(a0:term#term) (a1:(term#term)list).
                   ((ALL:(term#term->bool)->(term#term)list->bool)
                    (\(x':term#term).
                         ~(\((s':term),(s:term)).
                               (VFREE_IN:term->term->bool)
                               ((Var:(char)list->type->term)
                                (x:(char)list)
                               (ty:type))
                               (s':term) /\
                               (VFREE_IN:term->term->bool) (s:term)
                               (t:term))
                          (x':term#term))
                    ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                     (\((s':term),(s:term)).
                          ~((s:term) =
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type)))
                    (a1:(term#term)list))
                    ==> ~(?(y:(char)list) (ty':type).
                              (~((Var:(char)list->type->term)
                                 (x:(char)list)
                                 (ty:type) =
                                 (Var:(char)list->type->term)
                                 (y:(char)list)
                                 (ty':type)) /\
                               (VFREE_IN:term->term->bool)
                               ((Var:(char)list->type->term)
                                (y:(char)list)
                               (ty':type))
                               (t:term)) /\
                              (VFREE_IN:term->term->bool)
                              ((Var:(char)list->type->term)
                               (x:(char)list)
                              (ty:type))
                              ((REV_ASSOCD:term->(term#term)list->term->term)
                               ((Var:(char)list->type->term)
                                (y:(char)list)
                               (ty':type))
                               (a1:(term#term)list)
                              ((Var:(char)list->type->term)
                               (y:(char)list)
                              (ty':type)))))
                   ==> (ALL:(term#term->bool)->(term#term)list->bool)
                       (\(x':term#term).
                            ~(\((s':term),(s:term)).
                                  (VFREE_IN:term->term->bool)
                                  ((Var:(char)list->type->term)
                                   (x:(char)list)
                                  (ty:type))
                                  (s':term) /\
                                  (VFREE_IN:term->term->bool) (s:term)
                                  (t:term))
                             (x':term#term))
                       ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                        (\((s':term),(s:term)).
                             ~((s:term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type)))
                       ((CONS:term#term->(term#term)list->(term#term)list)
                        (a0:term#term)
                       (a1:(term#term)list)))
                   ==> ~(?(y:(char)list) (ty':type).
                             (~((Var:(char)list->type->term)
                                (x:(char)list)
                                (ty:type) =
                                (Var:(char)list->type->term)
                                (y:(char)list)
                                (ty':type)) /\
                              (VFREE_IN:term->term->bool)
                              ((Var:(char)list->type->term)
                               (y:(char)list)
                              (ty':type))
                              (t:term)) /\
                             (VFREE_IN:term->term->bool)
                             ((Var:(char)list->type->term)
                              (x:(char)list)
                             (ty:type))
                             ((REV_ASSOCD:term->(term#term)list->term->term)
                              ((Var:(char)list->type->term)
                               (y:(char)list)
                              (ty':type))
                              ((CONS:term#term->(term#term)list->(term#term)list)
                               (a0:term#term)
                              (a1:(term#term)list))
                             ((Var:(char)list->type->term)
                              (y:(char)list)
                             (ty':type))))) [43]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ALL; REV_ASSOCD; VFREE_IN]),10,13,15,42;
              !(l:(term#term)list).
                  (ALL:(term#term->bool)->(term#term)list->bool)
                  (\(x':term#term).
                       ~(\((s':term),(s:term)).
                             (VFREE_IN:term->term->bool)
                             ((Var:(char)list->type->term)
                              (x:(char)list)
                             (ty:type))
                             (s':term) /\
                             (VFREE_IN:term->term->bool) (s:term)
                             (t:term))
                        (x':term#term))
                  ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                   (\((s':term),(s:term)).
                        ~((s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)))
                  (l:(term#term)list))
                  ==> ~(?(y:(char)list) (ty':type).
                            (~((Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type) =
                               (Var:(char)list->type->term)
                               (y:(char)list)
                               (ty':type)) /\
                             (VFREE_IN:term->term->bool)
                             ((Var:(char)list->type->term)
                              (y:(char)list)
                             (ty':type))
                             (t:term)) /\
                            (VFREE_IN:term->term->bool)
                            ((Var:(char)list->type->term)
                             (x:(char)list)
                            (ty:type))
                            ((REV_ASSOCD:term->(term#term)list->term->term)
                             ((Var:(char)list->type->term)
                              (y:(char)list)
                             (ty':type))
                             (l:(term#term)list)
                            ((Var:(char)list->type->term)
                             (y:(char)list)
                            (ty':type)))) [44]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC list_INDUCT),10,13,15,43;
              (ALL:(term#term->bool)->(term#term)list->bool)
              (\(x':term#term).
                   ~(\((s':term),(s:term)).
                         (VFREE_IN:term->term->bool)
                         ((Var:(char)list->type->term) (x:(char)list)
                         (ty:type))
                         (s':term) /\
                         (VFREE_IN:term->term->bool) (s:term) (t:term))
                    (x':term#term))
              ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
               (\((s':term),(s:term)).
                    ~((s:term) =
                      (Var:(char)list->type->term) (x:(char)list)
                      (ty:type)))
              (ilist:(term#term)list))
              ==> ~(?(y:(char)list) (ty':type).
                        (~((Var:(char)list->type->term) (x:(char)list)
                           (ty:type) =
                           (Var:(char)list->type->term) (y:(char)list)
                           (ty':type)) /\
                         (VFREE_IN:term->term->bool)
                         ((Var:(char)list->type->term) (y:(char)list)
                         (ty':type))
                         (t:term)) /\
                        (VFREE_IN:term->term->bool)
                        ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                        ((REV_ASSOCD:term->(term#term)list->term->term)
                         ((Var:(char)list->type->term) (y:(char)list)
                         (ty':type))
                         (ilist:(term#term)list)
                        ((Var:(char)list->type->term) (y:(char)list)
                        (ty':type)))) [45]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC
  ((parse_term "ilist:(term#term)list"), (parse_term "l:(term#term)list"))),10,13,15,44;
              (ALL:(term#term->bool)->(term#term)list->bool)
              (\(x':term#term).
                   ~(\((s':term),(s:term)).
                         (VFREE_IN:term->term->bool)
                         ((Var:(char)list->type->term) (x:(char)list)
                         (ty:type))
                         (s':term) /\
                         (VFREE_IN:term->term->bool) (s:term) (t:term))
                    (x':term#term))
              (ilist':(term#term)list)
              ==> ~(?(y:(char)list) (ty':type).
                        (~((Var:(char)list->type->term) (x:(char)list)
                           (ty:type) =
                           (Var:(char)list->type->term) (y:(char)list)
                           (ty':type)) /\
                         (VFREE_IN:term->term->bool)
                         ((Var:(char)list->type->term) (y:(char)list)
                         (ty':type))
                         (t:term)) /\
                        (VFREE_IN:term->term->bool)
                        ((Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                        ((REV_ASSOCD:term->(term#term)list->term->term)
                         ((Var:(char)list->type->term) (y:(char)list)
                         (ty':type))
                         (ilist:(term#term)list)
                        ((Var:(char)list->type->term) (y:(char)list)
                        (ty':type)))) [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXPAND_TAC "ilist'"),10,13,15,45;
              ~(?(y:(char)list) (ty':type).
                    (~((Var:(char)list->type->term) (x:(char)list)
                       (ty:type) =
                       (Var:(char)list->type->term) (y:(char)list)
                       (ty':type)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty':type))
                     (t:term)) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                    ((REV_ASSOCD:term->(term#term)list->term->term)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty':type))
                     (ilist:(term#term)list)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type)))) [47]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_EX]))),10,13,15,38,46;
              ~(?(y:(char)list) (ty':type).
                    ~(~((Var:(char)list->type->term) (x:(char)list)
                        (ty:type) =
                        (Var:(char)list->type->term) (y:(char)list)
                        (ty':type))
                      ==> ~(VFREE_IN:term->term->bool)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))
                           (t:term)) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                    ((REV_ASSOCD:term->(term#term)list->term->term)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty':type))
                     (ilist:(term#term)list)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type)))) [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),10,13,15,38,47;
              (x:(char)list) = (u:(char)list) /\ (ty:type) = (uty:type)
              ==> ~(?(y:(char)list) (ty':type).
                        ~(~((Var:(char)list->type->term) (x:(char)list)
                            (ty:type) =
                            (Var:(char)list->type->term) (y:(char)list)
                            (ty':type))
                          ==> ~(VFREE_IN:term->term->bool)
                               ((Var:(char)list->type->term)
                                (y:(char)list)
                               (ty':type))
                               (t:term)) /\
                        (VFREE_IN:term->term->bool)
                        ((Var:(char)list->type->term) (u:(char)list)
                        (uty:type))
                        ((REV_ASSOCD:term->(term#term)list->term->term)
                         ((Var:(char)list->type->term) (y:(char)list)
                         (ty':type))
                         (ilist:(term#term)list)
                        ((Var:(char)list->type->term) (y:(char)list)
                        (ty':type)))) [49]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN ((o) SUBST_ALL_TAC SYM))),10,13,15,38,48;
              (Var:(char)list->type->term) (x:(char)list) (ty:type) =
              (Var:(char)list->type->term) (u:(char)list) (uty:type)
              ==> ~(?(y:(char)list) (ty':type).
                        ~(~((Var:(char)list->type->term) (x:(char)list)
                            (ty:type) =
                            (Var:(char)list->type->term) (y:(char)list)
                            (ty':type))
                          ==> ~(VFREE_IN:term->term->bool)
                               ((Var:(char)list->type->term)
                                (y:(char)list)
                               (ty':type))
                               (t:term)) /\
                        (VFREE_IN:term->term->bool)
                        ((Var:(char)list->type->term) (u:(char)list)
                        (uty:type))
                        ((REV_ASSOCD:term->(term#term)list->term->term)
                         ((Var:(char)list->type->term) (y:(char)list)
                         (ty':type))
                         (ilist:(term#term)list)
                        ((Var:(char)list->type->term) (y:(char)list)
                        (ty':type)))) [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [term_INJ]),10,13,15,38,49;
              ((Var:(char)list->type->term) (x:(char)list) (ty:type) =
               (Var:(char)list->type->term) (u:(char)list) (uty:type)
               ==> ~(?(y:(char)list) (ty':type).
                         ~(~((Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type) =
                             (Var:(char)list->type->term)
                             (y:(char)list)
                             (ty':type))
                           ==> ~(VFREE_IN:term->term->bool)
                                ((Var:(char)list->type->term)
                                 (y:(char)list)
                                (ty':type))
                                (t:term)) /\
                         (VFREE_IN:term->term->bool)
                         ((Var:(char)list->type->term) (u:(char)list)
                         (uty:type))
                         ((REV_ASSOCD:term->(term#term)list->term->term)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type))
                          (ilist:(term#term)list)
                         ((Var:(char)list->type->term) (y:(char)list)
                         (ty':type))))) /\
              (~((Var:(char)list->type->term) (x:(char)list) (ty:type) =
                 (Var:(char)list->type->term) (u:(char)list) (uty:type))
               ==> (?(y:(char)list) (ty':type).
                        (VFREE_IN:term->term->bool)
                        ((Var:(char)list->type->term) (y:(char)list)
                        (ty':type))
                        (t:term) /\
                        ~((Var:(char)list->type->term) (y:(char)list)
                          (ty':type) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)) /\
                        (VFREE_IN:term->term->bool)
                        ((Var:(char)list->type->term) (u:(char)list)
                        (uty:type))
                        ((REV_ASSOCD:term->(term#term)list->term->term)
                         ((Var:(char)list->type->term) (y:(char)list)
                         (ty':type))
                         (ilist:(term#term)list)
                        ((Var:(char)list->type->term) (y:(char)list)
                        (ty':type)))) =
                   (?(y:(char)list) (ty':type).
                        ~(~((Var:(char)list->type->term) (x:(char)list)
                            (ty:type) =
                            (Var:(char)list->type->term) (y:(char)list)
                            (ty':type))
                          ==> ~(VFREE_IN:term->term->bool)
                               ((Var:(char)list->type->term)
                                (y:(char)list)
                               (ty':type))
                               (t:term)) /\
                        (VFREE_IN:term->term->bool)
                        ((Var:(char)list->type->term) (u:(char)list)
                        (uty:type))
                        ((REV_ASSOCD:term->(term#term)list->term->term)
                         ((Var:(char)list->type->term) (y:(char)list)
                         (ty':type))
                         (ilist:(term#term)list)
                        ((Var:(char)list->type->term) (y:(char)list)
                        (ty':type))))) [51]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_ CONJ_TAC [ALL_TAC; MESON_TAC []]),10,13,15,38,50;
              ~(~((Var:(char)list->type->term) (x:(char)list) (ty:type) =
                  (Var:(char)list->type->term) (u:(char)list)
                  (uty:type))
                ==> ~(?(y:(char)list) (ty':type).
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type))
                          (t:term) /\
                          ~((Var:(char)list->type->term) (y:(char)list)
                            (ty':type) =
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type)) /\
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (u:(char)list)
                          (uty:type))
                          ((REV_ASSOCD:term->(term#term)list->term->term)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))
                           (ilist:(term#term)list)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type))))) =
              (?(y:(char)list) (ty':type).
                   ~(~((Var:(char)list->type->term) (x:(char)list)
                       (ty:type) =
                       (Var:(char)list->type->term) (y:(char)list)
                       (ty':type))
                     ==> ~(VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type))
                          (t:term)) /\
                   (VFREE_IN:term->term->bool)
                   ((Var:(char)list->type->term) (u:(char)list)
                   (uty:type))
                   ((REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (ilist:(term#term)list)
                   ((Var:(char)list->type->term) (y:(char)list)
                   (ty':type)))) [52]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term "(a ==> ~c) /\\ (~a ==> (b <=> c)) ==> (~(~a ==> ~b) <=> c)"))),10,13,15,38,51;
              ~(~((Var:(char)list->type->term) (x:(char)list) (ty:type) =
                  (Var:(char)list->type->term) (u:(char)list)
                  (uty:type))
                ==> ~(?(y:(char)list) (ty':type).
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type))
                          (t:term) /\
                          (if (Var:(char)list->type->term)
                              (y:(char)list)
                              (ty':type) =
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type)
                           then (Var:(char)list->type->term)
                                (y:(char)list)
                                (ty':type) =
                                (Var:(char)list->type->term)
                                (u:(char)list)
                                (uty:type)
                           else (VFREE_IN:term->term->bool)
                                ((Var:(char)list->type->term)
                                 (u:(char)list)
                                (uty:type))
                                ((REV_ASSOCD:term->(term#term)list->term->term)
                                 ((Var:(char)list->type->term)
                                  (y:(char)list)
                                 (ty':type))
                                 (ilist:(term#term)list)
                                ((Var:(char)list->type->term)
                                 (y:(char)list)
                                (ty':type)))))) =
              (?(y:(char)list) (ty':type).
                   ~(~((Var:(char)list->type->term) (x:(char)list)
                       (ty:type) =
                       (Var:(char)list->type->term) (y:(char)list)
                       (ty':type))
                     ==> ~(VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type))
                          (t:term)) /\
                   (VFREE_IN:term->term->bool)
                   ((Var:(char)list->type->term) (u:(char)list)
                   (uty:type))
                   ((REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (ilist:(term#term)list)
                   ((Var:(char)list->type->term) (y:(char)list)
                   (ty':type)))) [53]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [TAUT (parse_term "(if b then F else c) <=> ~b /\\ c")]),10,13,15,38,52;
              (~((Var:(char)list->type->term) (x:(char)list) (ty:type) =
                 (Var:(char)list->type->term) (u:(char)list) (uty:type)) /\
               (?(y:(char)list) (ty':type).
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (t:term) /\
                    (if (Var:(char)list->type->term) (y:(char)list)
                        (ty':type) =
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type)
                     then (Var:(char)list->type->term) (y:(char)list)
                          (ty':type) =
                          (Var:(char)list->type->term) (u:(char)list)
                          (uty:type)
                     else (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (u:(char)list)
                          (uty:type))
                          ((REV_ASSOCD:term->(term#term)list->term->term)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))
                           (ilist:(term#term)list)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type)))))) =
              (?(y:(char)list) (ty':type).
                   (~((Var:(char)list->type->term) (x:(char)list)
                      (ty:type) =
                      (Var:(char)list->type->term) (y:(char)list)
                      (ty':type)) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (t:term)) /\
                   (VFREE_IN:term->term->bool)
                   ((Var:(char)list->type->term) (u:(char)list)
                   (uty:type))
                   ((REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (ilist:(term#term)list)
                   ((Var:(char)list->type->term) (y:(char)list)
                   (ty':type)))) [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "~a /\\ b <=> ~(~a ==> ~b)")]),10,13,15,38,53;
              (~((Var:(char)list->type->term) (x:(char)list) (ty:type) =
                 (Var:(char)list->type->term) (u:(char)list) (uty:type)) /\
               (?(y:(char)list) (ty':type).
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (t:term) /\
                    (if ~((Var:(char)list->type->term) (y:(char)list)
                          (ty':type) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type))
                     then (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (u:(char)list)
                          (uty:type))
                          ((REV_ASSOCD:term->(term#term)list->term->term)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))
                           (ilist:(term#term)list)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type)))
                     else (Var:(char)list->type->term) (y:(char)list)
                          (ty':type) =
                          (Var:(char)list->type->term) (u:(char)list)
                          (uty:type)))) =
              (?(y:(char)list) (ty':type).
                   (~((Var:(char)list->type->term) (x:(char)list)
                      (ty:type) =
                      (Var:(char)list->type->term) (y:(char)list)
                      (ty':type)) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (t:term)) /\
                   (VFREE_IN:term->term->bool)
                   ((Var:(char)list->type->term) (u:(char)list)
                   (uty:type))
                   ((REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (ilist:(term#term)list)
                   ((Var:(char)list->type->term) (y:(char)list)
                   (ty':type)))) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [TAUT (parse_term "(if ~b then x:bool else y) <=> (if b then y else x)")]),10,13,15,38,54;
              (~((Var:(char)list->type->term) (x:(char)list) (ty:type) =
                 (Var:(char)list->type->term) (u:(char)list) (uty:type)) /\
               (?(y:(char)list) (ty':type).
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (t:term) /\
                    (if ~((Var:(char)list->type->term) (y:(char)list)
                          (ty':type) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type))
                     then (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (u:(char)list)
                          (uty:type))
                          ((REV_ASSOCD:term->(term#term)list->term->term)
                           ((Var:(char)list->type->term) (y:(char)list)
                           (ty':type))
                           (ilist:(term#term)list)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type)))
                     else (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (u:(char)list)
                          (uty:type))
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type))))) =
              (?(y:(char)list) (ty':type).
                   (~((Var:(char)list->type->term) (x:(char)list)
                      (ty:type) =
                      (Var:(char)list->type->term) (y:(char)list)
                      (ty':type)) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (t:term)) /\
                   (VFREE_IN:term->term->bool)
                   ((Var:(char)list->type->term) (u:(char)list)
                   (uty:type))
                   ((REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (ilist:(term#term)list)
                   ((Var:(char)list->type->term) (y:(char)list)
                   (ty':type)))) [56]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [VFREE_IN]),10,13,15,38,55;
              (~((Var:(char)list->type->term) (x:(char)list) (ty:type) =
                 (Var:(char)list->type->term) (u:(char)list) (uty:type)) /\
               (?(y:(char)list) (ty':type).
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (t:term) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (u:(char)list)
                    (uty:type))
                    (if ~((Var:(char)list->type->term) (y:(char)list)
                          (ty':type) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type))
                     then (REV_ASSOCD:term->(term#term)list->term->term)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type))
                          (ilist:(term#term)list)
                          ((Var:(char)list->type->term) (y:(char)list)
                          (ty':type))
                     else (Var:(char)list->type->term) (y:(char)list)
                          (ty':type)))) =
              (?(y:(char)list) (ty':type).
                   (~((Var:(char)list->type->term) (x:(char)list)
                      (ty:type) =
                      (Var:(char)list->type->term) (y:(char)list)
                      (ty':type)) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (t:term)) /\
                   (VFREE_IN:term->term->bool)
                   ((Var:(char)list->type->term) (u:(char)list)
                   (uty:type))
                   ((REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (ilist:(term#term)list)
                   ((Var:(char)list->type->term) (y:(char)list)
                   (ty':type)))) [57]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),10,13,15,38,56;
              (~((Var:(char)list->type->term) (x:(char)list) (ty:type) =
                 (Var:(char)list->type->term) (u:(char)list) (uty:type)) /\
               (?(y:(char)list) (ty':type).
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (t:term) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (u:(char)list)
                    (uty:type))
                    ((REV_ASSOCD:term->(term#term)list->term->term)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty':type))
                     ((FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                      (\((s':term),(s:term)).
                           ~((s:term) =
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type)))
                     (ilist:(term#term)list))
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))))) =
              (?(y:(char)list) (ty':type).
                   (~((Var:(char)list->type->term) (x:(char)list)
                      (ty:type) =
                      (Var:(char)list->type->term) (y:(char)list)
                      (ty':type)) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (t:term)) /\
                   (VFREE_IN:term->term->bool)
                   ((Var:(char)list->type->term) (u:(char)list)
                   (uty:type))
                   ((REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (ilist:(term#term)list)
                   ((Var:(char)list->type->term) (y:(char)list)
                   (ty':type)))) [58]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [REV_ASSOCD; REV_ASSOCD_FILTER]),10,13,15,38,57;
              (~((Var:(char)list->type->term) (x:(char)list) (ty:type) =
                 (Var:(char)list->type->term) (u:(char)list) (uty:type)) /\
               (?(y:(char)list) (ty:type).
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty:type))
                    (t:term) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (u:(char)list)
                    (uty:type))
                    ((REV_ASSOCD:term->(term#term)list->term->term)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty:type))
                     (ilist':(term#term)list)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty:type))))) =
              (?(y:(char)list) (ty':type).
                   (~((Var:(char)list->type->term) (x:(char)list)
                      (ty:type) =
                      (Var:(char)list->type->term) (y:(char)list)
                      (ty':type)) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (t:term)) /\
                   (VFREE_IN:term->term->bool)
                   ((Var:(char)list->type->term) (u:(char)list)
                   (uty:type))
                   ((REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (ilist:(term#term)list)
                   ((Var:(char)list->type->term) (y:(char)list)
                   (ty':type)))) [59]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXPAND_TAC "ilist'"),10,13,15,38,58;
              (~((Var:(char)list->type->term) (x:(char)list) (ty:type) =
                 (Var:(char)list->type->term) (u:(char)list) (uty:type)) /\
               (VFREE_IN:term->term->bool)
               ((Var:(char)list->type->term) (u:(char)list) (uty:type))
               ((VSUBST:(term#term)list->term->term)
                (ilist':(term#term)list)
               (t:term))) =
              (?(y:(char)list) (ty':type).
                   (~((Var:(char)list->type->term) (x:(char)list)
                      (ty:type) =
                      (Var:(char)list->type->term) (y:(char)list)
                      (ty':type)) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (t:term)) /\
                   (VFREE_IN:term->term->bool)
                   ((Var:(char)list->type->term) (u:(char)list)
                   (uty:type))
                   ((REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (ilist:(term#term)list)
                   ((Var:(char)list->type->term) (y:(char)list)
                   (ty':type)))) [60]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,13,15,38,59;
              (~((Var:(char)list->type->term) (x:(char)list) (ty:type) =
                 (Var:(char)list->type->term) (u:(char)list) (uty:type)) /\
               (VFREE_IN:term->term->bool)
               ((Var:(char)list->type->term) (u:(char)list) (uty:type))
               (t':term)) =
              (?(y:(char)list) (ty':type).
                   (~((Var:(char)list->type->term) (x:(char)list)
                      (ty:type) =
                      (Var:(char)list->type->term) (y:(char)list)
                      (ty':type)) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (t:term)) /\
                   (VFREE_IN:term->term->bool)
                   ((Var:(char)list->type->term) (u:(char)list)
                   (uty:type))
                   ((REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (ilist:(term#term)list)
                   ((Var:(char)list->type->term) (y:(char)list)
                   (ty':type)))) [61]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXPAND_TAC "t'"),10,13,15,38,60;
              (VFREE_IN:term->term->bool)
              ((Var:(char)list->type->term) (u:(char)list) (uty:type))
              ((Abs:(char)list->type->term->term) (x:(char)list)
               (ty:type)
              (t':term)) =
              (?(y:(char)list) (ty':type).
                   (~((Var:(char)list->type->term) (x:(char)list)
                      (ty:type) =
                      (Var:(char)list->type->term) (y:(char)list)
                      (ty':type)) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (t:term)) /\
                   (VFREE_IN:term->term->bool)
                   ((Var:(char)list->type->term) (u:(char)list)
                   (uty:type))
                   ((REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty':type))
                    (ilist:(term#term)list)
                   ((Var:(char)list->type->term) (y:(char)list)
                   (ty':type)))) [62]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VFREE_IN]),10,13,15,38,61;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT LET_TAC),10,13,15,38,62;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),10,13,15,16,37;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (LET_TAC),10,13,14;
      qed by MIZ3_HOL_BRANCHES [""] 1 (LET_TAC),10,12;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),10,11;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),9;
  !(a0:(char)list) (a1:type) (a2:term).
      (!(u:(char)list) (uty:type) (ilist:(term#term)list).
           (VFREE_IN:term->term->bool)
           ((Var:(char)list->type->term) (u:(char)list) (uty:type))
           ((VSUBST:(term#term)list->term->term)
            (ilist:(term#term)list)
           (a2:term)) =
           (?(y:(char)list) (ty:type).
                (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (y:(char)list) (ty:type))
                (a2:term) /\
                (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (u:(char)list)
                (uty:type))
                ((REV_ASSOCD:term->(term#term)list->term->term)
                 ((Var:(char)list->type->term) (y:(char)list)
                 (ty:type))
                 (ilist:(term#term)list)
                ((Var:(char)list->type->term) (y:(char)list) (ty:type)))))
      ==> (!(u:(char)list) (uty:type) (ilist:(term#term)list).
               (VFREE_IN:term->term->bool)
               ((Var:(char)list->type->term) (u:(char)list) (uty:type))
               (let (ilist':(term#term)list) =
                    (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                    (\((s':term),(s:term)).
                         ~((s:term) =
                           (Var:(char)list->type->term) (a0:(char)list)
                           (a1:type)))
                    (ilist:(term#term)list) in
                let (t':term) =
                    (VSUBST:(term#term)list->term->term)
                    (ilist':(term#term)list)
                    (a2:term) in
                if (EX:(term#term->bool)->(term#term)list->bool)
                   (\((s':term),(s:term)).
                        (VFREE_IN:term->term->bool)
                        ((Var:(char)list->type->term) (a0:(char)list)
                        (a1:type))
                        (s':term) /\
                        (VFREE_IN:term->term->bool) (s:term) (a2:term))
                   (ilist':(term#term)list)
                then let (z:(char)list) =
                         (VARIANT:term->(char)list->type->(char)list)
                         (t':term)
                         (a0:(char)list)
                         (a1:type) in
                     let (ilist'':(term#term)list) =
                         (CONS:term#term->(term#term)list->(term#term)list)
                         ((Var:(char)list->type->term) (z:(char)list)
                          (a1:type),
                          (Var:(char)list->type->term) (a0:(char)list)
                          (a1:type))
                         (ilist':(term#term)list) in
                     (Abs:(char)list->type->term->term) (z:(char)list)
                     (a1:type)
                     ((VSUBST:(term#term)list->term->term)
                      (ilist'':(term#term)list)
                     (a2:term))
                else (Abs:(char)list->type->term->term) (a0:(char)list)
                     (a1:type)
                     (t':term)) =
               (?(y:(char)list) (ty:type).
                    (~((Var:(char)list->type->term) (a0:(char)list)
                       (a1:type) =
                       (Var:(char)list->type->term) (y:(char)list)
                       (ty:type)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty:type))
                     (a2:term)) /\
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (u:(char)list)
                    (uty:type))
                    ((REV_ASSOCD:term->(term#term)list->term->term)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty:type))
                     (ilist:(term#term)list)
                    ((Var:(char)list->type->term) (y:(char)list)
                    (ty:type))))) [63] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x:string"; parse_term "ty:type"; parse_term "t:term"]),8;
  (!(a0:(char)list) (a1:type) (u:(char)list) (uty:type) 
       (ilist:(term#term)list).
       (VFREE_IN:term->term->bool)
       ((Var:(char)list->type->term) (u:(char)list) (uty:type))
       ((REV_ASSOCD:term->(term#term)list->term->term)
        ((Var:(char)list->type->term) (a0:(char)list) (a1:type))
        (ilist:(term#term)list)
       ((Var:(char)list->type->term) (a0:(char)list) (a1:type))) =
       (?(y:(char)list) (ty:type).
            (Var:(char)list->type->term) (a0:(char)list) (a1:type) =
            (Var:(char)list->type->term) (y:(char)list) (ty:type) /\
            (VFREE_IN:term->term->bool)
            ((Var:(char)list->type->term) (u:(char)list) (uty:type))
            ((REV_ASSOCD:term->(term#term)list->term->term)
             ((Var:(char)list->type->term) (y:(char)list) (ty:type))
             (ilist:(term#term)list)
            ((Var:(char)list->type->term) (y:(char)list) (ty:type))))) /\
  (!(a0:term) (a1:term).
       (!(u:(char)list) (uty:type) (ilist:(term#term)list).
            (VFREE_IN:term->term->bool)
            ((Var:(char)list->type->term) (u:(char)list) (uty:type))
            ((VSUBST:(term#term)list->term->term)
             (ilist:(term#term)list)
            (a0:term)) =
            (?(y:(char)list) (ty:type).
                 (VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (y:(char)list)
                 (ty:type))
                 (a0:term) /\
                 (VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (u:(char)list)
                 (uty:type))
                 ((REV_ASSOCD:term->(term#term)list->term->term)
                  ((Var:(char)list->type->term) (y:(char)list)
                  (ty:type))
                  (ilist:(term#term)list)
                 ((Var:(char)list->type->term) (y:(char)list)
                 (ty:type))))) /\
       (!(u:(char)list) (uty:type) (ilist:(term#term)list).
            (VFREE_IN:term->term->bool)
            ((Var:(char)list->type->term) (u:(char)list) (uty:type))
            ((VSUBST:(term#term)list->term->term)
             (ilist:(term#term)list)
            (a1:term)) =
            (?(y:(char)list) (ty:type).
                 (VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (y:(char)list)
                 (ty:type))
                 (a1:term) /\
                 (VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (u:(char)list)
                 (uty:type))
                 ((REV_ASSOCD:term->(term#term)list->term->term)
                  ((Var:(char)list->type->term) (y:(char)list)
                  (ty:type))
                  (ilist:(term#term)list)
                 ((Var:(char)list->type->term) (y:(char)list)
                 (ty:type)))))
       ==> (!(u:(char)list) (uty:type) (ilist:(term#term)list).
                ((VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (u:(char)list)
                 (uty:type))
                 ((VSUBST:(term#term)list->term->term)
                  (ilist:(term#term)list)
                 (a0:term)) \/
                 (VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (u:(char)list)
                 (uty:type))
                 ((VSUBST:(term#term)list->term->term)
                  (ilist:(term#term)list)
                 (a1:term))) =
                (?(y:(char)list) (ty:type).
                     ((VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty:type))
                      (a0:term) \/
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty:type))
                      (a1:term)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (u:(char)list)
                     (uty:type))
                     ((REV_ASSOCD:term->(term#term)list->term->term)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty:type))
                      (ilist:(term#term)list)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty:type)))))) /\
  (!(a0:(char)list) (a1:type) (a2:term).
       (!(u:(char)list) (uty:type) (ilist:(term#term)list).
            (VFREE_IN:term->term->bool)
            ((Var:(char)list->type->term) (u:(char)list) (uty:type))
            ((VSUBST:(term#term)list->term->term)
             (ilist:(term#term)list)
            (a2:term)) =
            (?(y:(char)list) (ty:type).
                 (VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (y:(char)list)
                 (ty:type))
                 (a2:term) /\
                 (VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (u:(char)list)
                 (uty:type))
                 ((REV_ASSOCD:term->(term#term)list->term->term)
                  ((Var:(char)list->type->term) (y:(char)list)
                  (ty:type))
                  (ilist:(term#term)list)
                 ((Var:(char)list->type->term) (y:(char)list)
                 (ty:type)))))
       ==> (!(u:(char)list) (uty:type) (ilist:(term#term)list).
                (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (u:(char)list)
                (uty:type))
                (let (ilist':(term#term)list) =
                     (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                     (\((s':term),(s:term)).
                          ~((s:term) =
                            (Var:(char)list->type->term)
                            (a0:(char)list)
                            (a1:type)))
                     (ilist:(term#term)list) in
                 let (t':term) =
                     (VSUBST:(term#term)list->term->term)
                     (ilist':(term#term)list)
                     (a2:term) in
                 if (EX:(term#term->bool)->(term#term)list->bool)
                    (\((s':term),(s:term)).
                         (VFREE_IN:term->term->bool)
                         ((Var:(char)list->type->term) (a0:(char)list)
                         (a1:type))
                         (s':term) /\
                         (VFREE_IN:term->term->bool) (s:term) (a2:term))
                    (ilist':(term#term)list)
                 then let (z:(char)list) =
                          (VARIANT:term->(char)list->type->(char)list)
                          (t':term)
                          (a0:(char)list)
                          (a1:type) in
                      let (ilist'':(term#term)list) =
                          (CONS:term#term->(term#term)list->(term#term)list)
                          ((Var:(char)list->type->term) (z:(char)list)
                           (a1:type),
                           (Var:(char)list->type->term) (a0:(char)list)
                           (a1:type))
                          (ilist':(term#term)list) in
                      (Abs:(char)list->type->term->term) (z:(char)list)
                      (a1:type)
                      ((VSUBST:(term#term)list->term->term)
                       (ilist'':(term#term)list)
                      (a2:term))
                 else (Abs:(char)list->type->term->term)
                      (a0:(char)list)
                      (a1:type)
                      (t':term)) =
                (?(y:(char)list) (ty:type).
                     (~((Var:(char)list->type->term) (a0:(char)list)
                        (a1:type) =
                        (Var:(char)list->type->term) (y:(char)list)
                        (ty:type)) /\
                      (VFREE_IN:term->term->bool)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty:type))
                      (a2:term)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (u:(char)list)
                     (uty:type))
                     ((REV_ASSOCD:term->(term#term)list->term->term)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty:type))
                      (ilist:(term#term)list)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty:type)))))) [64]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),2,7,63;
  (!(a0:(char)list) (a1:type) (u:(char)list) (uty:type) 
       (ilist:(term#term)list).
       (VFREE_IN:term->term->bool)
       ((Var:(char)list->type->term) (u:(char)list) (uty:type))
       ((VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
       ((Var:(char)list->type->term) (a0:(char)list) (a1:type))) =
       (?(y:(char)list) (ty:type).
            (VFREE_IN:term->term->bool)
            ((Var:(char)list->type->term) (y:(char)list) (ty:type))
            ((Var:(char)list->type->term) (a0:(char)list) (a1:type)) /\
            (VFREE_IN:term->term->bool)
            ((Var:(char)list->type->term) (u:(char)list) (uty:type))
            ((REV_ASSOCD:term->(term#term)list->term->term)
             ((Var:(char)list->type->term) (y:(char)list) (ty:type))
             (ilist:(term#term)list)
            ((Var:(char)list->type->term) (y:(char)list) (ty:type))))) /\
  (!(a:type) (u:(char)list) (uty:type) (ilist:(term#term)list).
       (VFREE_IN:term->term->bool)
       ((Var:(char)list->type->term) (u:(char)list) (uty:type))
       ((VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
       ((Equal:type->term) (a:type))) =
       (?(y:(char)list) (ty:type).
            (VFREE_IN:term->term->bool)
            ((Var:(char)list->type->term) (y:(char)list) (ty:type))
            ((Equal:type->term) (a:type)) /\
            (VFREE_IN:term->term->bool)
            ((Var:(char)list->type->term) (u:(char)list) (uty:type))
            ((REV_ASSOCD:term->(term#term)list->term->term)
             ((Var:(char)list->type->term) (y:(char)list) (ty:type))
             (ilist:(term#term)list)
            ((Var:(char)list->type->term) (y:(char)list) (ty:type))))) /\
  (!(a:type) (u:(char)list) (uty:type) (ilist:(term#term)list).
       (VFREE_IN:term->term->bool)
       ((Var:(char)list->type->term) (u:(char)list) (uty:type))
       ((VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
       ((Select:type->term) (a:type))) =
       (?(y:(char)list) (ty:type).
            (VFREE_IN:term->term->bool)
            ((Var:(char)list->type->term) (y:(char)list) (ty:type))
            ((Select:type->term) (a:type)) /\
            (VFREE_IN:term->term->bool)
            ((Var:(char)list->type->term) (u:(char)list) (uty:type))
            ((REV_ASSOCD:term->(term#term)list->term->term)
             ((Var:(char)list->type->term) (y:(char)list) (ty:type))
             (ilist:(term#term)list)
            ((Var:(char)list->type->term) (y:(char)list) (ty:type))))) /\
  (!(a0:term) (a1:term).
       (!(u:(char)list) (uty:type) (ilist:(term#term)list).
            (VFREE_IN:term->term->bool)
            ((Var:(char)list->type->term) (u:(char)list) (uty:type))
            ((VSUBST:(term#term)list->term->term)
             (ilist:(term#term)list)
            (a0:term)) =
            (?(y:(char)list) (ty:type).
                 (VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (y:(char)list)
                 (ty:type))
                 (a0:term) /\
                 (VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (u:(char)list)
                 (uty:type))
                 ((REV_ASSOCD:term->(term#term)list->term->term)
                  ((Var:(char)list->type->term) (y:(char)list)
                  (ty:type))
                  (ilist:(term#term)list)
                 ((Var:(char)list->type->term) (y:(char)list)
                 (ty:type))))) /\
       (!(u:(char)list) (uty:type) (ilist:(term#term)list).
            (VFREE_IN:term->term->bool)
            ((Var:(char)list->type->term) (u:(char)list) (uty:type))
            ((VSUBST:(term#term)list->term->term)
             (ilist:(term#term)list)
            (a1:term)) =
            (?(y:(char)list) (ty:type).
                 (VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (y:(char)list)
                 (ty:type))
                 (a1:term) /\
                 (VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (u:(char)list)
                 (uty:type))
                 ((REV_ASSOCD:term->(term#term)list->term->term)
                  ((Var:(char)list->type->term) (y:(char)list)
                  (ty:type))
                  (ilist:(term#term)list)
                 ((Var:(char)list->type->term) (y:(char)list)
                 (ty:type)))))
       ==> (!(u:(char)list) (uty:type) (ilist:(term#term)list).
                (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (u:(char)list)
                (uty:type))
                ((VSUBST:(term#term)list->term->term)
                 (ilist:(term#term)list)
                ((Comb:term->term->term) (a0:term) (a1:term))) =
                (?(y:(char)list) (ty:type).
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty:type))
                     ((Comb:term->term->term) (a0:term) (a1:term)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (u:(char)list)
                     (uty:type))
                     ((REV_ASSOCD:term->(term#term)list->term->term)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty:type))
                      (ilist:(term#term)list)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty:type)))))) /\
  (!(a0:(char)list) (a1:type) (a2:term).
       (!(u:(char)list) (uty:type) (ilist:(term#term)list).
            (VFREE_IN:term->term->bool)
            ((Var:(char)list->type->term) (u:(char)list) (uty:type))
            ((VSUBST:(term#term)list->term->term)
             (ilist:(term#term)list)
            (a2:term)) =
            (?(y:(char)list) (ty:type).
                 (VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (y:(char)list)
                 (ty:type))
                 (a2:term) /\
                 (VFREE_IN:term->term->bool)
                 ((Var:(char)list->type->term) (u:(char)list)
                 (uty:type))
                 ((REV_ASSOCD:term->(term#term)list->term->term)
                  ((Var:(char)list->type->term) (y:(char)list)
                  (ty:type))
                  (ilist:(term#term)list)
                 ((Var:(char)list->type->term) (y:(char)list)
                 (ty:type)))))
       ==> (!(u:(char)list) (uty:type) (ilist:(term#term)list).
                (VFREE_IN:term->term->bool)
                ((Var:(char)list->type->term) (u:(char)list)
                (uty:type))
                ((VSUBST:(term#term)list->term->term)
                 (ilist:(term#term)list)
                ((Abs:(char)list->type->term->term) (a0:(char)list)
                 (a1:type)
                (a2:term))) =
                (?(y:(char)list) (ty:type).
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty:type))
                     ((Abs:(char)list->type->term->term)
                      (a0:(char)list)
                      (a1:type)
                     (a2:term)) /\
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (u:(char)list)
                     (uty:type))
                     ((REV_ASSOCD:term->(term#term)list->term->term)
                      ((Var:(char)list->type->term) (y:(char)list)
                      (ty:type))
                      (ilist:(term#term)list)
                     ((Var:(char)list->type->term) (y:(char)list)
                     (ty:type)))))) [65]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [VFREE_IN; VSUBST; term_DISTINCT]),64;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),65;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Sum type to model exception-raising.                                      *)
(* ------------------------------------------------------------------------- *)

let result_INDUCT,result_RECURSION = define_type
 "result = Clash term | Result term";;

let result_INJ = (Miz3_inline.theorem "@binding:Model/syntax.ml:495:4:result_INJ:0" {miz|(!(a:term) (a':term).
     ((Clash:term->result) (a:term) = (Clash:term->result) (a':term)) =
     (a:term) =
     (a':term)) /\
(!(a:term) (a':term).
     ((Result:term->result) (a:term) = (Result:term->result) (a':term)) =
     (a:term) =
     (a':term)) [1] by ACCEPT_TAC (injectivity "result");
|miz});;

let result_DISTINCT = (Miz3_inline.theorem "@binding:Model/syntax.ml:497:4:result_DISTINCT:0" {miz|!(a:term) (a':term).
    ~((Clash:term->result) (a:term) = (Result:term->result) (a':term)) [1] by ACCEPT_TAC (distinctness "result");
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
  ("@binding:Model/syntax.ml:528:4:SIZEOF_VSUBST:0", {miz|!(t:term) (ilist:(term#term)list).
    (!(s':term) (s:term).
         (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
         (ilist:(term#term)list)
         ==> (?(x:(char)list) (ty:type).
                  (s':term) =
                  (Var:(char)list->type->term) (x:(char)list) (ty:type)))
    ==> (sizeof:term->num)
        ((VSUBST:(term#term)list->term->term) (ilist:(term#term)list)
        (t:term)) =
        (sizeof:term->num) (t:term) [1]
proof
  !(x:(char)list) (ty:type) (ilist:(term#term)list).
      (!(s':term) (s:term).
           (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
           (ilist:(term#term)list)
           ==> (?(x:(char)list) (ty:type).
                    (s':term) =
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type)))
      ==> (sizeof:term->num)
          ((REV_ASSOCD:term->(term#term)list->term->term)
           ((Var:(char)list->type->term) (x:(char)list) (ty:type))
           (ilist:(term#term)list)
          ((Var:(char)list->type->term) (x:(char)list) (ty:type))) =
          1 [2]
  proof
    let x be (char)list;
    let ty be type;
    !(s:term) (s':term) (l:(term#term)list).
        ((!(s':term) (s:term).
              (MEM:term#term->(term#term)list->bool)
              ((s':term),(s:term))
              (l:(term#term)list)
              ==> (?(x:(char)list) (ty:type).
                       (s':term) =
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type)))
         ==> (sizeof:term->num)
             ((REV_ASSOCD:term->(term#term)list->term->term)
              ((Var:(char)list->type->term) (x:(char)list) (ty:type))
              (l:(term#term)list)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))) =
             1)
        ==> (!(s'':term) (s''':term).
                 (s'':term),(s''':term) = (s':term),(s:term) \/
                 (MEM:term#term->(term#term)list->bool)
                 ((s'':term),(s''':term))
                 (l:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s'':term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)))
        ==> (sizeof:term->num)
            (if (s:term) =
                (Var:(char)list->type->term) (x:(char)list) (ty:type)
             then (s':term)
             else (REV_ASSOCD:term->(term#term)list->term->term)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (l:(term#term)list)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))) =
            1 [3]
    proof
      let s s' be term;
      let l be (term#term)list;
      (!(s'':term) (s''':term).
           (s'':term) = (s':term) /\ (s''':term) = (s:term) \/
           (MEM:term#term->(term#term)list->bool)
           ((s'':term),(s''':term))
           (l:(term#term)list)
           ==> (?(x:(char)list) (ty:type).
                    (s'':term) =
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type)))
      ==> ((!(s':term) (s:term).
                (MEM:term#term->(term#term)list->bool)
                ((s':term),(s:term))
                (l:(term#term)list)
                ==> (?(x:(char)list) (ty:type).
                         (s':term) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type)))
           ==> (sizeof:term->num)
               ((REV_ASSOCD:term->(term#term)list->term->term)
                ((Var:(char)list->type->term) (x:(char)list) (ty:type))
                (l:(term#term)list)
               ((Var:(char)list->type->term) (x:(char)list) (ty:type))) =
               1)
      ==> (sizeof:term->num)
          (if (s:term) =
              (Var:(char)list->type->term) (x:(char)list) (ty:type)
           then (s':term)
           else (REV_ASSOCD:term->(term#term)list->term->term)
                ((Var:(char)list->type->term) (x:(char)list) (ty:type))
                (l:(term#term)list)
                ((Var:(char)list->type->term) (x:(char)list) (ty:type))) =
          1 [4]
      proof
        assume !(s'':term) (s''':term).
                   (s'':term) = (s':term) /\ (s''':term) = (s:term) \/
                   (MEM:term#term->(term#term)list->bool)
                   ((s'':term),(s''':term))
                   (l:(term#term)list)
                   ==> (?(x:(char)list) (ty:type).
                            (s'':term) =
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type)) [5];
        assume (!(s':term) (s:term).
                    (MEM:term#term->(term#term)list->bool)
                    ((s':term),(s:term))
                    (l:(term#term)list)
                    ==> (?(x:(char)list) (ty:type).
                             (s':term) =
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type)))
               ==> (sizeof:term->num)
                   ((REV_ASSOCD:term->(term#term)list->term->term)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                    (l:(term#term)list)
                   ((Var:(char)list->type->term) (x:(char)list)
                   (ty:type))) =
                   1 [6];
        (s:term) =
        (Var:(char)list->type->term) (x:(char)list) (ty:type)
        ==> (sizeof:term->num) (s':term) = 1 [7]
        proof
          assume (s:term) =
                 (Var:(char)list->type->term) (x:(char)list) (ty:type) [8];
          (sizeof:term->num) (s':term) = 1 [9]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [sizeof]),6,5,8;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC []),6,5,8,9;
        ~((s:term) =
          (Var:(char)list->type->term) (x:(char)list) (ty:type))
        ==> (sizeof:term->num)
            ((REV_ASSOCD:term->(term#term)list->term->term)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))
             (l:(term#term)list)
            ((Var:(char)list->type->term) (x:(char)list) (ty:type))) =
            1 [10]
        proof
          assume ~((s:term) =
                   (Var:(char)list->type->term) (x:(char)list)
                   (ty:type)) [11];
          (sizeof:term->num)
          ((REV_ASSOCD:term->(term#term)list->term->term)
           ((Var:(char)list->type->term) (x:(char)list) (ty:type))
           (l:(term#term)list)
          ((Var:(char)list->type->term) (x:(char)list) (ty:type))) =
          1 [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [sizeof]),6,5,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC []),6,5,11,12;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),6,5,7,10;
      ((!(s':term) (s:term).
            (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
            (l:(term#term)list)
            ==> (?(x:(char)list) (ty:type).
                     (s':term) =
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type)))
       ==> (sizeof:term->num)
           ((REV_ASSOCD:term->(term#term)list->term->term)
            ((Var:(char)list->type->term) (x:(char)list) (ty:type))
            (l:(term#term)list)
           ((Var:(char)list->type->term) (x:(char)list) (ty:type))) =
           1)
      ==> (!(s'':term) (s''':term).
               (s'':term) = (s':term) /\ (s''':term) = (s:term) \/
               (MEM:term#term->(term#term)list->bool)
               ((s'':term),(s''':term))
               (l:(term#term)list)
               ==> (?(x:(char)list) (ty:type).
                        (s'':term) =
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type)))
      ==> (sizeof:term->num)
          (if (s:term) =
              (Var:(char)list->type->term) (x:(char)list) (ty:type)
           then (s':term)
           else (REV_ASSOCD:term->(term#term)list->term->term)
                ((Var:(char)list->type->term) (x:(char)list) (ty:type))
                (l:(term#term)list)
                ((Var:(char)list->type->term) (x:(char)list) (ty:type))) =
          1 [13] by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),4;
    qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PAIR_EQ]),13;
    !(p1:term) (p2:term) (a1:(term#term)list).
        ((!(s':term) (s:term).
              (MEM:term#term->(term#term)list->bool)
              ((s':term),(s:term))
              (a1:(term#term)list)
              ==> (?(x:(char)list) (ty:type).
                       (s':term) =
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type)))
         ==> (sizeof:term->num)
             ((REV_ASSOCD:term->(term#term)list->term->term)
              ((Var:(char)list->type->term) (x:(char)list) (ty:type))
              (a1:(term#term)list)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))) =
             1)
        ==> (!(s':term) (s:term).
                 (s':term),(s:term) = (p1:term),(p2:term) \/
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (a1:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s':term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)))
        ==> (sizeof:term->num)
            (if (p2:term) =
                (Var:(char)list->type->term) (x:(char)list) (ty:type)
             then (p1:term)
             else (REV_ASSOCD:term->(term#term)list->term->term)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))
                  (a1:(term#term)list)
                  ((Var:(char)list->type->term) (x:(char)list)
                  (ty:type))) =
            1 [14]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "s':term"; parse_term "s:term"; parse_term "l:(term#term)list"]),3;
    ((!(s':term) (s:term).
          (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
          []
          ==> (?(x:(char)list) (ty:type).
                   (s':term) =
                   (Var:(char)list->type->term) (x:(char)list)
                   (ty:type)))
     ==> (sizeof:term->num)
         ((REV_ASSOCD:term->(term#term)list->term->term)
          ((Var:(char)list->type->term) (x:(char)list) (ty:type))
          []
         ((Var:(char)list->type->term) (x:(char)list) (ty:type))) =
         1) /\
    (!(a0:term#term) (a1:(term#term)list).
         ((!(s':term) (s:term).
               (MEM:term#term->(term#term)list->bool)
               ((s':term),(s:term))
               (a1:(term#term)list)
               ==> (?(x:(char)list) (ty:type).
                        (s':term) =
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type)))
          ==> (sizeof:term->num)
              ((REV_ASSOCD:term->(term#term)list->term->term)
               ((Var:(char)list->type->term) (x:(char)list) (ty:type))
               (a1:(term#term)list)
              ((Var:(char)list->type->term) (x:(char)list) (ty:type))) =
              1)
         ==> (!(s':term) (s:term).
                  (MEM:term#term->(term#term)list->bool)
                  ((s':term),(s:term))
                  ((CONS:term#term->(term#term)list->(term#term)list)
                   (a0:term#term)
                  (a1:(term#term)list))
                  ==> (?(x:(char)list) (ty:type).
                           (s':term) =
                           (Var:(char)list->type->term) (x:(char)list)
                           (ty:type)))
         ==> (sizeof:term->num)
             ((REV_ASSOCD:term->(term#term)list->term->term)
              ((Var:(char)list->type->term) (x:(char)list) (ty:type))
              ((CONS:term#term->(term#term)list->(term#term)list)
               (a0:term#term)
              (a1:(term#term)list))
             ((Var:(char)list->type->term) (x:(char)list) (ty:type))) =
             1) [15]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEM; REV_ASSOCD; sizeof; FORALL_PAIR_THM]),14;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC list_INDUCT),15;
  !(a0:(char)list) (a1:type) (ilist:(term#term)list).
      (!(s':term) (s:term).
           (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
           (ilist:(term#term)list)
           ==> (?(x:(char)list) (ty:type).
                    (s':term) =
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty:type)))
      ==> (sizeof:term->num)
          ((REV_ASSOCD:term->(term#term)list->term->term)
           ((Var:(char)list->type->term) (a0:(char)list) (a1:type))
           (ilist:(term#term)list)
          ((Var:(char)list->type->term) (a0:(char)list) (a1:type))) =
          1 [16]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:string"; parse_term "ty:type"]),2;
  !(a0:term) (a1:term).
      (!(ilist:(term#term)list).
           (!(s':term) (s:term).
                (MEM:term#term->(term#term)list->bool)
                ((s':term),(s:term))
                (ilist:(term#term)list)
                ==> (?(x:(char)list) (ty:type).
                         (s':term) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type)))
           ==> (sizeof:term->num)
               ((VSUBST:(term#term)list->term->term)
                (ilist:(term#term)list)
               (a0:term)) =
               (sizeof:term->num) (a0:term)) /\
      (!(ilist:(term#term)list).
           (!(s':term) (s:term).
                (MEM:term#term->(term#term)list->bool)
                ((s':term),(s:term))
                (ilist:(term#term)list)
                ==> (?(x:(char)list) (ty:type).
                         (s':term) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type)))
           ==> (sizeof:term->num)
               ((VSUBST:(term#term)list->term->term)
                (ilist:(term#term)list)
               (a1:term)) =
               (sizeof:term->num) (a1:term))
      ==> (!(ilist:(term#term)list).
               (!(s':term) (s:term).
                    (MEM:term#term->(term#term)list->bool)
                    ((s':term),(s:term))
                    (ilist:(term#term)list)
                    ==> (?(x:(char)list) (ty:type).
                             (s':term) =
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type)))
               ==> 1 +
                   (sizeof:term->num)
                   ((VSUBST:(term#term)list->term->term)
                    (ilist:(term#term)list)
                   (a0:term)) +
                   (sizeof:term->num)
                   ((VSUBST:(term#term)list->term->term)
                    (ilist:(term#term)list)
                   (a1:term)) =
                   1 +
                   (sizeof:term->num) (a0:term) +
                   (sizeof:term->num) (a1:term)) [17] from MESON_TAC [];
  !(x:(char)list) (ty:type) (t:term).
      (!(ilist:(term#term)list).
           (!(s':term) (s:term).
                (MEM:term#term->(term#term)list->bool)
                ((s':term),(s:term))
                (ilist:(term#term)list)
                ==> (?(x:(char)list) (ty:type).
                         (s':term) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type)))
           ==> (sizeof:term->num)
               ((VSUBST:(term#term)list->term->term)
                (ilist:(term#term)list)
               (t:term)) =
               (sizeof:term->num) (t:term))
      ==> (!(ilist:(term#term)list).
               (!(s':term) (s:term).
                    (MEM:term#term->(term#term)list->bool)
                    ((s':term),(s:term))
                    (ilist:(term#term)list)
                    ==> (?(x:(char)list) (ty:type).
                             (s':term) =
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type)))
               ==> (sizeof:term->num)
                   (let (ilist':(term#term)list) =
                        (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                        (\((s':term),(s:term)).
                             ~((s:term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type)))
                        (ilist:(term#term)list) in
                    let (t':term) =
                        (VSUBST:(term#term)list->term->term)
                        (ilist':(term#term)list)
                        (t:term) in
                    if (EX:(term#term->bool)->(term#term)list->bool)
                       (\((s':term),(s:term)).
                            (VFREE_IN:term->term->bool)
                            ((Var:(char)list->type->term)
                             (x:(char)list)
                            (ty:type))
                            (s':term) /\
                            (VFREE_IN:term->term->bool) (s:term)
                            (t:term))
                       (ilist':(term#term)list)
                    then let (z:(char)list) =
                             (VARIANT:term->(char)list->type->(char)list)
                             (t':term)
                             (x:(char)list)
                             (ty:type) in
                         let (ilist'':(term#term)list) =
                             (CONS:term#term->(term#term)list->(term#term)list)
                             ((Var:(char)list->type->term)
                              (z:(char)list)
                              (ty:type),
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type))
                             (ilist':(term#term)list) in
                         (Abs:(char)list->type->term->term)
                         (z:(char)list)
                         (ty:type)
                         ((VSUBST:(term#term)list->term->term)
                          (ilist'':(term#term)list)
                         (t:term))
                    else (Abs:(char)list->type->term->term)
                         (x:(char)list)
                         (ty:type)
                         (t':term)) =
                   2 + (sizeof:term->num) (t:term)) [18]
  proof
    let x be (char)list;
    let ty be type;
    let t be term;
    (!(ilist:(term#term)list).
         (!(s':term) (s:term).
              (MEM:term#term->(term#term)list->bool)
              ((s':term),(s:term))
              (ilist:(term#term)list)
              ==> (?(x:(char)list) (ty:type).
                       (s':term) =
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type)))
         ==> (sizeof:term->num)
             ((VSUBST:(term#term)list->term->term)
              (ilist:(term#term)list)
             (t:term)) =
             (sizeof:term->num) (t:term))
    ==> (!(ilist:(term#term)list).
             (!(s':term) (s:term).
                  (MEM:term#term->(term#term)list->bool)
                  ((s':term),(s:term))
                  (ilist:(term#term)list)
                  ==> (?(x:(char)list) (ty:type).
                           (s':term) =
                           (Var:(char)list->type->term) (x:(char)list)
                           (ty:type)))
             ==> (sizeof:term->num)
                 (let (ilist':(term#term)list) =
                      (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                      (\((s':term),(s:term)).
                           ~((s:term) =
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type)))
                      (ilist:(term#term)list) in
                  let (t':term) =
                      (VSUBST:(term#term)list->term->term)
                      (ilist':(term#term)list)
                      (t:term) in
                  if (EX:(term#term->bool)->(term#term)list->bool)
                     (\((s':term),(s:term)).
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (x:(char)list)
                          (ty:type))
                          (s':term) /\
                          (VFREE_IN:term->term->bool) (s:term) (t:term))
                     (ilist':(term#term)list)
                  then let (z:(char)list) =
                           (VARIANT:term->(char)list->type->(char)list)
                           (t':term)
                           (x:(char)list)
                           (ty:type) in
                       let (ilist'':(term#term)list) =
                           (CONS:term#term->(term#term)list->(term#term)list)
                           ((Var:(char)list->type->term) (z:(char)list)
                            (ty:type),
                            (Var:(char)list->type->term) (x:(char)list)
                            (ty:type))
                           (ilist':(term#term)list) in
                       (Abs:(char)list->type->term->term)
                       (z:(char)list)
                       (ty:type)
                       ((VSUBST:(term#term)list->term->term)
                        (ilist'':(term#term)list)
                       (t:term))
                  else (Abs:(char)list->type->term->term)
                       (x:(char)list)
                       (ty:type)
                       (t':term)) =
                 2 + (sizeof:term->num) (t:term)) [19]
    proof
      assume !(ilist:(term#term)list).
                 (!(s':term) (s:term).
                      (MEM:term#term->(term#term)list->bool)
                      ((s':term),(s:term))
                      (ilist:(term#term)list)
                      ==> (?(x:(char)list) (ty:type).
                               (s':term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type)))
                 ==> (sizeof:term->num)
                     ((VSUBST:(term#term)list->term->term)
                      (ilist:(term#term)list)
                     (t:term)) =
                     (sizeof:term->num) (t:term) [20];
      !(ilist:(term#term)list).
          (!(s':term) (s:term).
               (MEM:term#term->(term#term)list->bool)
               ((s':term),(s:term))
               (ilist:(term#term)list)
               ==> (?(x:(char)list) (ty:type).
                        (s':term) =
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type)))
          ==> (sizeof:term->num)
              (let (ilist':(term#term)list) =
                   (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                   (\((s':term),(s:term)).
                        ~((s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)))
                   (ilist:(term#term)list) in
               let (t':term) =
                   (VSUBST:(term#term)list->term->term)
                   (ilist':(term#term)list)
                   (t:term) in
               if (EX:(term#term->bool)->(term#term)list->bool)
                  (\((s':term),(s:term)).
                       (VFREE_IN:term->term->bool)
                       ((Var:(char)list->type->term) (x:(char)list)
                       (ty:type))
                       (s':term) /\
                       (VFREE_IN:term->term->bool) (s:term) (t:term))
                  (ilist':(term#term)list)
               then let (z:(char)list) =
                        (VARIANT:term->(char)list->type->(char)list)
                        (t':term)
                        (x:(char)list)
                        (ty:type) in
                    let (ilist'':(term#term)list) =
                        (CONS:term#term->(term#term)list->(term#term)list)
                        ((Var:(char)list->type->term) (z:(char)list)
                         (ty:type),
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type))
                        (ilist':(term#term)list) in
                    (Abs:(char)list->type->term->term) (z:(char)list)
                    (ty:type)
                    ((VSUBST:(term#term)list->term->term)
                     (ilist'':(term#term)list)
                    (t:term))
               else (Abs:(char)list->type->term->term) (x:(char)list)
                    (ty:type)
                    (t':term)) =
              2 + (sizeof:term->num) (t:term) [21]
      proof
        let ilist be (term#term)list;
        (!(s':term) (s:term).
             (MEM:term#term->(term#term)list->bool)
             ((s':term),(s:term))
             (ilist:(term#term)list)
             ==> (?(x:(char)list) (ty:type).
                      (s':term) =
                      (Var:(char)list->type->term) (x:(char)list)
                      (ty:type)))
        ==> (sizeof:term->num)
            (let (ilist':(term#term)list) =
                 (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                 (\((s':term),(s:term)).
                      ~((s:term) =
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type)))
                 (ilist:(term#term)list) in
             let (t':term) =
                 (VSUBST:(term#term)list->term->term)
                 (ilist':(term#term)list)
                 (t:term) in
             if (EX:(term#term->bool)->(term#term)list->bool)
                (\((s':term),(s:term)).
                     (VFREE_IN:term->term->bool)
                     ((Var:(char)list->type->term) (x:(char)list)
                     (ty:type))
                     (s':term) /\
                     (VFREE_IN:term->term->bool) (s:term) (t:term))
                (ilist':(term#term)list)
             then let (z:(char)list) =
                      (VARIANT:term->(char)list->type->(char)list)
                      (t':term)
                      (x:(char)list)
                      (ty:type) in
                  let (ilist'':(term#term)list) =
                      (CONS:term#term->(term#term)list->(term#term)list)
                      ((Var:(char)list->type->term) (z:(char)list)
                       (ty:type),
                       (Var:(char)list->type->term) (x:(char)list)
                       (ty:type))
                      (ilist':(term#term)list) in
                  (Abs:(char)list->type->term->term) (z:(char)list)
                  (ty:type)
                  ((VSUBST:(term#term)list->term->term)
                   (ilist'':(term#term)list)
                  (t:term))
             else (Abs:(char)list->type->term->term) (x:(char)list)
                  (ty:type)
                  (t':term)) =
            2 + (sizeof:term->num) (t:term) [22]
        proof
          assume !(s':term) (s:term).
                     (MEM:term#term->(term#term)list->bool)
                     ((s':term),(s:term))
                     (ilist:(term#term)list)
                     ==> (?(x:(char)list) (ty:type).
                              (s':term) =
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type)) [23];
          !(ilist':(term#term)list).
              (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
              (\((s':term),(s:term)).
                   ~((s:term) =
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type)))
              (ilist:(term#term)list) =
              (ilist':(term#term)list)
              ==> (sizeof:term->num)
                  (let (t':term) =
                       (VSUBST:(term#term)list->term->term)
                       (ilist':(term#term)list)
                       (t:term) in
                   if (EX:(term#term->bool)->(term#term)list->bool)
                      (\((s':term),(s:term)).
                           (VFREE_IN:term->term->bool)
                           ((Var:(char)list->type->term) (x:(char)list)
                           (ty:type))
                           (s':term) /\
                           (VFREE_IN:term->term->bool) (s:term)
                           (t:term))
                      (ilist':(term#term)list)
                   then let (z:(char)list) =
                            (VARIANT:term->(char)list->type->(char)list)
                            (t':term)
                            (x:(char)list)
                            (ty:type) in
                        let (ilist'':(term#term)list) =
                            (CONS:term#term->(term#term)list->(term#term)list)
                            ((Var:(char)list->type->term)
                             (z:(char)list)
                             (ty:type),
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type))
                            (ilist':(term#term)list) in
                        (Abs:(char)list->type->term->term)
                        (z:(char)list)
                        (ty:type)
                        ((VSUBST:(term#term)list->term->term)
                         (ilist'':(term#term)list)
                        (t:term))
                   else (Abs:(char)list->type->term->term)
                        (x:(char)list)
                        (ty:type)
                        (t':term)) =
                  2 + (sizeof:term->num) (t:term) [24]
          proof
            let ilist' be (term#term)list;
            assume (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                   (\((s':term),(s:term)).
                        ~((s:term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)))
                   (ilist:(term#term)list) =
                   (ilist':(term#term)list) [25];
            !(t':term).
                (VSUBST:(term#term)list->term->term)
                (ilist':(term#term)list)
                (t:term) =
                (t':term)
                ==> (sizeof:term->num)
                    (if (EX:(term#term->bool)->(term#term)list->bool)
                        (\((s':term),(s:term)).
                             (VFREE_IN:term->term->bool)
                             ((Var:(char)list->type->term)
                              (x:(char)list)
                             (ty:type))
                             (s':term) /\
                             (VFREE_IN:term->term->bool) (s:term)
                             (t:term))
                        (ilist':(term#term)list)
                     then let (z:(char)list) =
                              (VARIANT:term->(char)list->type->(char)list)
                              (t':term)
                              (x:(char)list)
                              (ty:type) in
                          let (ilist'':(term#term)list) =
                              (CONS:term#term->(term#term)list->(term#term)list)
                              ((Var:(char)list->type->term)
                               (z:(char)list)
                               (ty:type),
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type))
                              (ilist':(term#term)list) in
                          (Abs:(char)list->type->term->term)
                          (z:(char)list)
                          (ty:type)
                          ((VSUBST:(term#term)list->term->term)
                           (ilist'':(term#term)list)
                          (t:term))
                     else (Abs:(char)list->type->term->term)
                          (x:(char)list)
                          (ty:type)
                          (t':term)) =
                    2 + (sizeof:term->num) (t:term) [26]
            proof
              let t' be term;
              assume (VSUBST:(term#term)list->term->term)
                     (ilist':(term#term)list)
                     (t:term) =
                     (t':term) [27];
              (EX:(term#term->bool)->(term#term)list->bool)
              (\((s':term),(s:term)).
                   (VFREE_IN:term->term->bool)
                   ((Var:(char)list->type->term) (x:(char)list)
                   (ty:type))
                   (s':term) /\
                   (VFREE_IN:term->term->bool) (s:term) (t:term))
              (ilist':(term#term)list)
              ==> (sizeof:term->num)
                  (let (z:(char)list) =
                       (VARIANT:term->(char)list->type->(char)list)
                       (t':term)
                       (x:(char)list)
                       (ty:type) in
                   let (ilist'':(term#term)list) =
                       (CONS:term#term->(term#term)list->(term#term)list)
                       ((Var:(char)list->type->term) (z:(char)list)
                        (ty:type),
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                       (ilist':(term#term)list) in
                   (Abs:(char)list->type->term->term) (z:(char)list)
                   (ty:type)
                   ((VSUBST:(term#term)list->term->term)
                    (ilist'':(term#term)list)
                   (t:term))) =
                  2 + (sizeof:term->num) (t:term) [28]
              proof
                assume (EX:(term#term->bool)->(term#term)list->bool)
                       (\((s':term),(s:term)).
                          (VFREE_IN:term->term->bool)
                          ((Var:(char)list->type->term) (x:(char)list)
                          (ty:type))
                          (s':term) /\
                          (VFREE_IN:term->term->bool) (s:term) (t:term))
                       (ilist':(term#term)list) [29];
                !(z:(char)list) (ilist'':(term#term)list).
                    (CONS:term#term->(term#term)list->(term#term)list)
                    ((Var:(char)list->type->term) (z:(char)list)
                     (ty:type),
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type))
                    (ilist':(term#term)list) =
                    (ilist'':(term#term)list)
                    ==> (VARIANT:term->(char)list->type->(char)list)
                        (t':term)
                        (x:(char)list)
                        (ty:type) =
                        (z:(char)list)
                    ==> (sizeof:term->num)
                        ((Abs:(char)list->type->term->term)
                         (z:(char)list)
                         (ty:type)
                        ((VSUBST:(term#term)list->term->term)
                         (ilist'':(term#term)list)
                        (t:term))) =
                        2 + (sizeof:term->num) (t:term) [30]
                proof
                  let z be (char)list;
                  let ilist'' be (term#term)list;
                  assume (CONS:term#term->(term#term)list->(term#term)list)
                         ((Var:(char)list->type->term) (z:(char)list)
                          (ty:type),
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type))
                         (ilist':(term#term)list) =
                         (ilist'':(term#term)list) [31];
                  assume (VARIANT:term->(char)list->type->(char)list)
                         (t':term)
                         (x:(char)list)
                         (ty:type) =
                         (z:(char)list) [32];
                  !(s':term) (s:term).
                      (s':term) =
                      (Var:(char)list->type->term) (z:(char)list)
                      (ty:type) /\
                      (s:term) =
                      (Var:(char)list->type->term) (x:(char)list)
                      (ty:type) \/
                      (MEM:term#term->(term#term)list->bool)
                      ((s':term),(s:term))
                      (ilist':(term#term)list)
                      ==> (?(x:(char)list) (ty:type).
                               (s':term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type)) [33]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEM_FILTER]),23,25,27,29,32,31;
                  !(s':term) (s:term).
                      (MEM:term#term->(term#term)list->bool)
                      ((s':term),(s:term))
                      ((CONS:term#term->(term#term)list->(term#term)list)
                       ((Var:(char)list->type->term) (z:(char)list)
                        (ty:type),
                        (Var:(char)list->type->term) (x:(char)list)
                        (ty:type))
                      (ilist':(term#term)list))
                      ==> (?(x:(char)list) (ty:type).
                               (s':term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type)) [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MEM; PAIR_EQ]),23,25,27,29,32,31,33;
                  !(s':term) (s:term).
                      (MEM:term#term->(term#term)list->bool)
                      ((s':term),(s:term))
                      (ilist'':(term#term)list)
                      ==> (?(x:(char)list) (ty:type).
                               (s':term) =
                               (Var:(char)list->type->term)
                               (x:(char)list)
                               (ty:type)) [35]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "ilist''"),23,25,27,29,32,31,34;
                  (sizeof:term->num)
                  ((VSUBST:(term#term)list->term->term)
                   (ilist'':(term#term)list)
                  (t:term)) =
                  (sizeof:term->num) (t:term) [36]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),20,23,25,27,29,32,31,35;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [sizeof; EQ_ADD_LCANCEL]),20,23,25,27,29,32,31,36;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),20,23,25,27,29,30;
              ~(EX:(term#term->bool)->(term#term)list->bool)
               (\((s':term),(s:term)).
                    (VFREE_IN:term->term->bool)
                    ((Var:(char)list->type->term) (x:(char)list)
                    (ty:type))
                    (s':term) /\
                    (VFREE_IN:term->term->bool) (s:term) (t:term))
               (ilist':(term#term)list)
              ==> (sizeof:term->num)
                  ((Abs:(char)list->type->term->term) (x:(char)list)
                   (ty:type)
                  (t':term)) =
                  2 + (sizeof:term->num) (t:term) [37]
              proof
                assume ~(EX:(term#term->bool)->(term#term)list->bool)
                        (\((s':term),(s:term)).
                             (VFREE_IN:term->term->bool)
                             ((Var:(char)list->type->term)
                              (x:(char)list)
                             (ty:type))
                             (s':term) /\
                             (VFREE_IN:term->term->bool) (s:term)
                             (t:term))
                        (ilist':(term#term)list) [38];
                (sizeof:term->num) (t':term) =
                (sizeof:term->num) (t:term) [39]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [MEM_FILTER]),20,23,25,27,38;
                (sizeof:term->num)
                ((Abs:(char)list->type->term->term) (x:(char)list)
                 (ty:type)
                (t':term)) =
                2 + (sizeof:term->num) (t:term) [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [sizeof; EQ_ADD_LCANCEL]),20,23,25,27,38,39;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),20,23,25,27,38,40;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),20,23,25,27,28,37;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (LET_TAC),20,23,25,26;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (LET_TAC),20,23,24;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),20,22;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "ilist:(term#term)list")),20,21;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),19;
  !(a0:(char)list) (a1:type) (a2:term).
      (!(ilist:(term#term)list).
           (!(s':term) (s:term).
                (MEM:term#term->(term#term)list->bool)
                ((s':term),(s:term))
                (ilist:(term#term)list)
                ==> (?(x:(char)list) (ty:type).
                         (s':term) =
                         (Var:(char)list->type->term) (x:(char)list)
                         (ty:type)))
           ==> (sizeof:term->num)
               ((VSUBST:(term#term)list->term->term)
                (ilist:(term#term)list)
               (a2:term)) =
               (sizeof:term->num) (a2:term))
      ==> (!(ilist:(term#term)list).
               (!(s':term) (s:term).
                    (MEM:term#term->(term#term)list->bool)
                    ((s':term),(s:term))
                    (ilist:(term#term)list)
                    ==> (?(x:(char)list) (ty:type).
                             (s':term) =
                             (Var:(char)list->type->term)
                             (x:(char)list)
                             (ty:type)))
               ==> (sizeof:term->num)
                   (let (ilist':(term#term)list) =
                        (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                        (\((s':term),(s:term)).
                             ~((s:term) =
                               (Var:(char)list->type->term)
                               (a0:(char)list)
                               (a1:type)))
                        (ilist:(term#term)list) in
                    let (t':term) =
                        (VSUBST:(term#term)list->term->term)
                        (ilist':(term#term)list)
                        (a2:term) in
                    if (EX:(term#term->bool)->(term#term)list->bool)
                       (\((s':term),(s:term)).
                            (VFREE_IN:term->term->bool)
                            ((Var:(char)list->type->term)
                             (a0:(char)list)
                            (a1:type))
                            (s':term) /\
                            (VFREE_IN:term->term->bool) (s:term)
                            (a2:term))
                       (ilist':(term#term)list)
                    then let (z:(char)list) =
                             (VARIANT:term->(char)list->type->(char)list)
                             (t':term)
                             (a0:(char)list)
                             (a1:type) in
                         let (ilist'':(term#term)list) =
                             (CONS:term#term->(term#term)list->(term#term)list)
                             ((Var:(char)list->type->term)
                              (z:(char)list)
                              (a1:type),
                              (Var:(char)list->type->term)
                              (a0:(char)list)
                              (a1:type))
                             (ilist':(term#term)list) in
                         (Abs:(char)list->type->term->term)
                         (z:(char)list)
                         (a1:type)
                         ((VSUBST:(term#term)list->term->term)
                          (ilist'':(term#term)list)
                         (a2:term))
                    else (Abs:(char)list->type->term->term)
                         (a0:(char)list)
                         (a1:type)
                         (t':term)) =
                   2 + (sizeof:term->num) (a2:term)) [41] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x:string"; parse_term "ty:type"; parse_term "t:term"]),18;
  (!(a0:term) (a1:term).
       (!(ilist:(term#term)list).
            (!(s':term) (s:term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (ilist:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s':term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)))
            ==> (sizeof:term->num)
                ((VSUBST:(term#term)list->term->term)
                 (ilist:(term#term)list)
                (a0:term)) =
                (sizeof:term->num) (a0:term)) /\
       (!(ilist:(term#term)list).
            (!(s':term) (s:term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (ilist:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s':term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)))
            ==> (sizeof:term->num)
                ((VSUBST:(term#term)list->term->term)
                 (ilist:(term#term)list)
                (a1:term)) =
                (sizeof:term->num) (a1:term))
       ==> (!(ilist:(term#term)list).
                (!(s':term) (s:term).
                     (MEM:term#term->(term#term)list->bool)
                     ((s':term),(s:term))
                     (ilist:(term#term)list)
                     ==> (?(x:(char)list) (ty:type).
                              (s':term) =
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type)))
                ==> 1 +
                    (sizeof:term->num)
                    ((VSUBST:(term#term)list->term->term)
                     (ilist:(term#term)list)
                    (a0:term)) +
                    (sizeof:term->num)
                    ((VSUBST:(term#term)list->term->term)
                     (ilist:(term#term)list)
                    (a1:term)) =
                    1 +
                    (sizeof:term->num) (a0:term) +
                    (sizeof:term->num) (a1:term))) /\
  (!(a0:(char)list) (a1:type) (a2:term).
       (!(ilist:(term#term)list).
            (!(s':term) (s:term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (ilist:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s':term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)))
            ==> (sizeof:term->num)
                ((VSUBST:(term#term)list->term->term)
                 (ilist:(term#term)list)
                (a2:term)) =
                (sizeof:term->num) (a2:term))
       ==> (!(ilist:(term#term)list).
                (!(s':term) (s:term).
                     (MEM:term#term->(term#term)list->bool)
                     ((s':term),(s:term))
                     (ilist:(term#term)list)
                     ==> (?(x:(char)list) (ty:type).
                              (s':term) =
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type)))
                ==> (sizeof:term->num)
                    (let (ilist':(term#term)list) =
                         (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                         (\((s':term),(s:term)).
                              ~((s:term) =
                                (Var:(char)list->type->term)
                                (a0:(char)list)
                                (a1:type)))
                         (ilist:(term#term)list) in
                     let (t':term) =
                         (VSUBST:(term#term)list->term->term)
                         (ilist':(term#term)list)
                         (a2:term) in
                     if (EX:(term#term->bool)->(term#term)list->bool)
                        (\((s':term),(s:term)).
                             (VFREE_IN:term->term->bool)
                             ((Var:(char)list->type->term)
                              (a0:(char)list)
                             (a1:type))
                             (s':term) /\
                             (VFREE_IN:term->term->bool) (s:term)
                             (a2:term))
                        (ilist':(term#term)list)
                     then let (z:(char)list) =
                              (VARIANT:term->(char)list->type->(char)list)
                              (t':term)
                              (a0:(char)list)
                              (a1:type) in
                          let (ilist'':(term#term)list) =
                              (CONS:term#term->(term#term)list->(term#term)list)
                              ((Var:(char)list->type->term)
                               (z:(char)list)
                               (a1:type),
                               (Var:(char)list->type->term)
                               (a0:(char)list)
                               (a1:type))
                              (ilist':(term#term)list) in
                          (Abs:(char)list->type->term->term)
                          (z:(char)list)
                          (a1:type)
                          ((VSUBST:(term#term)list->term->term)
                           (ilist'':(term#term)list)
                          (a2:term))
                     else (Abs:(char)list->type->term->term)
                          (a0:(char)list)
                          (a1:type)
                          (t':term)) =
                    2 + (sizeof:term->num) (a2:term))) [42]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),17,41;
  (!(a0:(char)list) (a1:type) (ilist:(term#term)list).
       (!(s':term) (s:term).
            (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
            (ilist:(term#term)list)
            ==> (?(x:(char)list) (ty:type).
                     (s':term) =
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type)))
       ==> (sizeof:term->num)
           ((REV_ASSOCD:term->(term#term)list->term->term)
            ((Var:(char)list->type->term) (a0:(char)list) (a1:type))
            (ilist:(term#term)list)
           ((Var:(char)list->type->term) (a0:(char)list) (a1:type))) =
           1) /\
  (!(a0:term) (a1:term).
       (!(ilist:(term#term)list).
            (!(s':term) (s:term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (ilist:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s':term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)))
            ==> (sizeof:term->num)
                ((VSUBST:(term#term)list->term->term)
                 (ilist:(term#term)list)
                (a0:term)) =
                (sizeof:term->num) (a0:term)) /\
       (!(ilist:(term#term)list).
            (!(s':term) (s:term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (ilist:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s':term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)))
            ==> (sizeof:term->num)
                ((VSUBST:(term#term)list->term->term)
                 (ilist:(term#term)list)
                (a1:term)) =
                (sizeof:term->num) (a1:term))
       ==> (!(ilist:(term#term)list).
                (!(s':term) (s:term).
                     (MEM:term#term->(term#term)list->bool)
                     ((s':term),(s:term))
                     (ilist:(term#term)list)
                     ==> (?(x:(char)list) (ty:type).
                              (s':term) =
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type)))
                ==> 1 +
                    (sizeof:term->num)
                    ((VSUBST:(term#term)list->term->term)
                     (ilist:(term#term)list)
                    (a0:term)) +
                    (sizeof:term->num)
                    ((VSUBST:(term#term)list->term->term)
                     (ilist:(term#term)list)
                    (a1:term)) =
                    1 +
                    (sizeof:term->num) (a0:term) +
                    (sizeof:term->num) (a1:term))) /\
  (!(a0:(char)list) (a1:type) (a2:term).
       (!(ilist:(term#term)list).
            (!(s':term) (s:term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (ilist:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s':term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)))
            ==> (sizeof:term->num)
                ((VSUBST:(term#term)list->term->term)
                 (ilist:(term#term)list)
                (a2:term)) =
                (sizeof:term->num) (a2:term))
       ==> (!(ilist:(term#term)list).
                (!(s':term) (s:term).
                     (MEM:term#term->(term#term)list->bool)
                     ((s':term),(s:term))
                     (ilist:(term#term)list)
                     ==> (?(x:(char)list) (ty:type).
                              (s':term) =
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type)))
                ==> (sizeof:term->num)
                    (let (ilist':(term#term)list) =
                         (FILTER:(term#term->bool)->(term#term)list->(term#term)list)
                         (\((s':term),(s:term)).
                              ~((s:term) =
                                (Var:(char)list->type->term)
                                (a0:(char)list)
                                (a1:type)))
                         (ilist:(term#term)list) in
                     let (t':term) =
                         (VSUBST:(term#term)list->term->term)
                         (ilist':(term#term)list)
                         (a2:term) in
                     if (EX:(term#term->bool)->(term#term)list->bool)
                        (\((s':term),(s:term)).
                             (VFREE_IN:term->term->bool)
                             ((Var:(char)list->type->term)
                              (a0:(char)list)
                             (a1:type))
                             (s':term) /\
                             (VFREE_IN:term->term->bool) (s:term)
                             (a2:term))
                        (ilist':(term#term)list)
                     then let (z:(char)list) =
                              (VARIANT:term->(char)list->type->(char)list)
                              (t':term)
                              (a0:(char)list)
                              (a1:type) in
                          let (ilist'':(term#term)list) =
                              (CONS:term#term->(term#term)list->(term#term)list)
                              ((Var:(char)list->type->term)
                               (z:(char)list)
                               (a1:type),
                               (Var:(char)list->type->term)
                               (a0:(char)list)
                               (a1:type))
                              (ilist':(term#term)list) in
                          (Abs:(char)list->type->term->term)
                          (z:(char)list)
                          (a1:type)
                          ((VSUBST:(term#term)list->term->term)
                           (ilist'':(term#term)list)
                          (a2:term))
                     else (Abs:(char)list->type->term->term)
                          (a0:(char)list)
                          (a1:type)
                          (t':term)) =
                    2 + (sizeof:term->num) (a2:term))) [43]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),16,42;
  (!(a0:(char)list) (a1:type) (ilist:(term#term)list).
       (!(s':term) (s:term).
            (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
            (ilist:(term#term)list)
            ==> (?(x:(char)list) (ty:type).
                     (s':term) =
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type)))
       ==> (sizeof:term->num)
           ((VSUBST:(term#term)list->term->term)
            (ilist:(term#term)list)
           ((Var:(char)list->type->term) (a0:(char)list) (a1:type))) =
           (sizeof:term->num)
           ((Var:(char)list->type->term) (a0:(char)list) (a1:type))) /\
  (!(a:type) (ilist:(term#term)list).
       (!(s':term) (s:term).
            (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
            (ilist:(term#term)list)
            ==> (?(x:(char)list) (ty:type).
                     (s':term) =
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type)))
       ==> (sizeof:term->num)
           ((VSUBST:(term#term)list->term->term)
            (ilist:(term#term)list)
           ((Equal:type->term) (a:type))) =
           (sizeof:term->num) ((Equal:type->term) (a:type))) /\
  (!(a:type) (ilist:(term#term)list).
       (!(s':term) (s:term).
            (MEM:term#term->(term#term)list->bool) ((s':term),(s:term))
            (ilist:(term#term)list)
            ==> (?(x:(char)list) (ty:type).
                     (s':term) =
                     (Var:(char)list->type->term) (x:(char)list)
                     (ty:type)))
       ==> (sizeof:term->num)
           ((VSUBST:(term#term)list->term->term)
            (ilist:(term#term)list)
           ((Select:type->term) (a:type))) =
           (sizeof:term->num) ((Select:type->term) (a:type))) /\
  (!(a0:term) (a1:term).
       (!(ilist:(term#term)list).
            (!(s':term) (s:term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (ilist:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s':term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)))
            ==> (sizeof:term->num)
                ((VSUBST:(term#term)list->term->term)
                 (ilist:(term#term)list)
                (a0:term)) =
                (sizeof:term->num) (a0:term)) /\
       (!(ilist:(term#term)list).
            (!(s':term) (s:term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (ilist:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s':term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)))
            ==> (sizeof:term->num)
                ((VSUBST:(term#term)list->term->term)
                 (ilist:(term#term)list)
                (a1:term)) =
                (sizeof:term->num) (a1:term))
       ==> (!(ilist:(term#term)list).
                (!(s':term) (s:term).
                     (MEM:term#term->(term#term)list->bool)
                     ((s':term),(s:term))
                     (ilist:(term#term)list)
                     ==> (?(x:(char)list) (ty:type).
                              (s':term) =
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type)))
                ==> (sizeof:term->num)
                    ((VSUBST:(term#term)list->term->term)
                     (ilist:(term#term)list)
                    ((Comb:term->term->term) (a0:term) (a1:term))) =
                    (sizeof:term->num)
                    ((Comb:term->term->term) (a0:term) (a1:term)))) /\
  (!(a0:(char)list) (a1:type) (a2:term).
       (!(ilist:(term#term)list).
            (!(s':term) (s:term).
                 (MEM:term#term->(term#term)list->bool)
                 ((s':term),(s:term))
                 (ilist:(term#term)list)
                 ==> (?(x:(char)list) (ty:type).
                          (s':term) =
                          (Var:(char)list->type->term) (x:(char)list)
                          (ty:type)))
            ==> (sizeof:term->num)
                ((VSUBST:(term#term)list->term->term)
                 (ilist:(term#term)list)
                (a2:term)) =
                (sizeof:term->num) (a2:term))
       ==> (!(ilist:(term#term)list).
                (!(s':term) (s:term).
                     (MEM:term#term->(term#term)list->bool)
                     ((s':term),(s:term))
                     (ilist:(term#term)list)
                     ==> (?(x:(char)list) (ty:type).
                              (s':term) =
                              (Var:(char)list->type->term)
                              (x:(char)list)
                              (ty:type)))
                ==> (sizeof:term->num)
                    ((VSUBST:(term#term)list->term->term)
                     (ilist:(term#term)list)
                    ((Abs:(char)list->type->term->term) (a0:(char)list)
                     (a1:type)
                    (a2:term))) =
                    (sizeof:term->num)
                    ((Abs:(char)list->type->term->term) (a0:(char)list)
                     (a1:type)
                    (a2:term)))) [44]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [VSUBST; sizeof]),43;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),44;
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
  ("@binding:Model/syntax.ml:554:4:INST_CORE_EXISTS:0", {miz|?(INST_CORE:(term#term)list->(type#type)list->term->result).
    (!(env:(term#term)list) (tyin:(type#type)list) (x:(char)list) 
         (ty:type).
         (INST_CORE:(term#term)list->(type#type)list->term->result)
         (env:(term#term)list)
         (tyin:(type#type)list)
         ((Var:(char)list->type->term) (x:(char)list) (ty:type)) =
         (let (tm:term) =
              (Var:(char)list->type->term) (x:(char)list) (ty:type)
          and (tm':term) =
              (Var:(char)list->type->term) (x:(char)list)
              ((TYPE_SUBST:(type#type)list->type->type)
               (tyin:(type#type)list)
              (ty:type)) in
          if (REV_ASSOCD:term->(term#term)list->term->term) (tm':term)
             (env:(term#term)list)
             (tm:term) =
             (tm:term)
          then (Result:term->result) (tm':term)
          else (Clash:term->result) (tm':term))) /\
    (!(env:(term#term)list) (tyin:(type#type)list) (ty:type).
         (INST_CORE:(term#term)list->(type#type)list->term->result)
         (env:(term#term)list)
         (tyin:(type#type)list)
         ((Equal:type->term) (ty:type)) =
         (Result:term->result)
         ((Equal:type->term)
         ((TYPE_SUBST:(type#type)list->type->type)
          (tyin:(type#type)list)
         (ty:type)))) /\
    (!(env:(term#term)list) (tyin:(type#type)list) (ty:type).
         (INST_CORE:(term#term)list->(type#type)list->term->result)
         (env:(term#term)list)
         (tyin:(type#type)list)
         ((Select:type->term) (ty:type)) =
         (Result:term->result)
         ((Select:type->term)
         ((TYPE_SUBST:(type#type)list->type->type)
          (tyin:(type#type)list)
         (ty:type)))) /\
    (!(env:(term#term)list) (tyin:(type#type)list) (s:term) 
         (t:term).
         (INST_CORE:(term#term)list->(type#type)list->term->result)
         (env:(term#term)list)
         (tyin:(type#type)list)
         ((Comb:term->term->term) (s:term) (t:term)) =
         (let (sres:result) =
              (INST_CORE:(term#term)list->(type#type)list->term->result)
              (env:(term#term)list)
              (tyin:(type#type)list)
              (s:term) in
          if (IS_CLASH:result->bool) (sres:result)
          then (sres:result)
          else let (tres:result) =
                   (INST_CORE:(term#term)list->(type#type)list->term->result)
                   (env:(term#term)list)
                   (tyin:(type#type)list)
                   (t:term) in
               if (IS_CLASH:result->bool) (tres:result)
               then (tres:result)
               else let (s':term) = (RESULT:result->term) (sres:result)
                    and (t':term) = (RESULT:result->term) (tres:result) in
                    (Result:term->result)
                    ((Comb:term->term->term) (s':term) (t':term)))) /\
    (!(env:(term#term)list) (tyin:(type#type)list) (x:(char)list) 
         (ty:type) (t:term).
         (INST_CORE:(term#term)list->(type#type)list->term->result)
         (env:(term#term)list)
         (tyin:(type#type)list)
         ((Abs:(char)list->type->term->term) (x:(char)list) (ty:type)
         (t:term)) =
         (let (ty':type) =
              (TYPE_SUBST:(type#type)list->type->type)
              (tyin:(type#type)list)
              (ty:type) in
          let (env':(term#term)list) =
              (CONS:term#term->(term#term)list->(term#term)list)
              ((Var:(char)list->type->term) (x:(char)list) (ty:type),
               (Var:(char)list->type->term) (x:(char)list) (ty':type))
              (env:(term#term)list) in
          let (tres:result) =
              (INST_CORE:(term#term)list->(type#type)list->term->result)
              (env':(term#term)list)
              (tyin:(type#type)list)
              (t:term) in
          if (IS_RESULT:result->bool) (tres:result)
          then (Result:term->result)
               ((Abs:(char)list->type->term->term) (x:(char)list)
                (ty':type)
               ((RESULT:result->term) (tres:result)))
          else let (w:term) = (CLASH:result->term) (tres:result) in
               if ~((w:term) =
                    (Var:(char)list->type->term) (x:(char)list)
                    (ty':type))
               then (tres:result)
               else let (x':(char)list) =
                        (VARIANT:term->(char)list->type->(char)list)
                        ((RESULT:result->term)
                        ((INST_CORE:(term#term)list->(type#type)list->term->result)
                         []
                         (tyin:(type#type)list)
                        (t:term)))
                        (x:(char)list)
                        (ty':type) in
                    (INST_CORE:(term#term)list->(type#type)list->term->result)
                    (env:(term#term)list)
                    (tyin:(type#type)list)
                    ((Abs:(char)list->type->term->term) (x':(char)list)
                     (ty:type)
                    ((VSUBST:(term#term)list->term->term)
                     [(Var:(char)list->type->term) (x':(char)list)
                      (ty:type),
                      (Var:(char)list->type->term) (x:(char)list)
                      (ty:type)]
                    (t:term))))) [1]
proof
  !(INST_CORE':(term#term)list#(type#type)list#term->result) (x:(char)list) 
      (ty:type) (env:(term#term)list) (tyin:(type#type)list) (t:term).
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
      ==> (sizeof:term->num) (t:term) < 2 + (sizeof:term->num) (t:term) [2]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let x be (char)list;
    let ty be type;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let t be term;
    assume (IS_RESULT:result->bool)
           ((INST_CORE':(term#term)list#(type#type)list#term->result)
           ((CONS:term#term->(term#term)list->(term#term)list)
            ((Var:(char)list->type->term) (x:(char)list) (ty:type),
             (Var:(char)list->type->term) (x:(char)list)
             ((TYPE_SUBST:(type#type)list->type->type)
              (tyin:(type#type)list)
             (ty:type)))
            (env:(term#term)list),
            (tyin:(type#type)list),
            (t:term))) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),3;
  !(INST_CORE':(term#term)list#(type#type)list#term->result) (x:(char)list) 
      (ty:type) (env:(term#term)list) (tyin:(type#type)list) (t:term).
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
      ==> (sizeof:term->num) (t:term) < 2 + (sizeof:term->num) (t:term) [4]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let x be (char)list;
    let ty be type;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let t be term;
    assume ~(IS_RESULT:result->bool)
            ((INST_CORE':(term#term)list#(type#type)list#term->result)
            ((CONS:term#term->(term#term)list->(term#term)list)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type),
              (Var:(char)list->type->term) (x:(char)list)
              ((TYPE_SUBST:(type#type)list->type->type)
               (tyin:(type#type)list)
              (ty:type)))
             (env:(term#term)list),
             (tyin:(type#type)list),
             (t:term))) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),5;
  !(INST_CORE':(term#term)list#(type#type)list#term->result) (x:(char)list) 
      (ty:type) (env:(term#term)list) (tyin:(type#type)list) (t:term).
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
      ==> ~(IS_RESULT:result->bool)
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
      ==> (sizeof:term->num) (t:term) < 2 + (sizeof:term->num) (t:term) [6]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let x be (char)list;
    let ty be type;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let t be term;
    assume (CLASH:result->term)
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
           (ty:type)) [7];
    assume ~(IS_RESULT:result->bool)
            ((INST_CORE':(term#term)list#(type#type)list#term->result)
            ((CONS:term#term->(term#term)list->(term#term)list)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type),
              (Var:(char)list->type->term) (x:(char)list)
              ((TYPE_SUBST:(type#type)list->type->type)
               (tyin:(type#type)list)
              (ty:type)))
             (env:(term#term)list),
             (tyin:(type#type)list),
             (t:term))) [8];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),8,7;
  !(INST_CORE':(term#term)list#(type#type)list#term->result) (x:(char)list) 
      (ty:type) (env:(term#term)list) (tyin:(type#type)list) (t:term).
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
      ==> ~(IS_RESULT:result->bool)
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
      ==> (sizeof:term->num) (t:term) <=
          2 + (sizeof:term->num) (t:term) [9]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let x be (char)list;
    let ty be type;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let t be term;
    assume ~((CLASH:result->term)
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
             (ty:type))) [10];
    assume ~(IS_RESULT:result->bool)
            ((INST_CORE':(term#term)list#(type#type)list#term->result)
            ((CONS:term#term->(term#term)list->(term#term)list)
             ((Var:(char)list->type->term) (x:(char)list) (ty:type),
              (Var:(char)list->type->term) (x:(char)list)
              ((TYPE_SUBST:(type#type)list->type->type)
               (tyin:(type#type)list)
              (ty:type)))
             (env:(term#term)list),
             (tyin:(type#type)list),
             (t:term))) [11];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),11,10;
  !(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
      (tyin:(type#type)list) (s:term) (t:term).
      (IS_CLASH:result->bool)
      ((INST_CORE':(term#term)list#(type#type)list#term->result)
      ((env:(term#term)list),(tyin:(type#type)list),(s:term)))
      ==> (sizeof:term->num) (s:term) <=
          1 + (sizeof:term->num) (s:term) + (sizeof:term->num) (t:term) [12]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let s t be term;
    assume (IS_CLASH:result->bool)
           ((INST_CORE':(term#term)list#(type#type)list#term->result)
           ((env:(term#term)list),(tyin:(type#type)list),(s:term))) [13];
  qed by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),13;
  !(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
      (tyin:(type#type)list) (s:term) (t:term).
      ~(IS_CLASH:result->bool)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((env:(term#term)list),(tyin:(type#type)list),(s:term)))
      ==> (sizeof:term->num) (t:term) <
          1 + (sizeof:term->num) (s:term) + (sizeof:term->num) (t:term) [14]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let s t be term;
    assume ~(IS_CLASH:result->bool)
            ((INST_CORE':(term#term)list#(type#type)list#term->result)
            ((env:(term#term)list),(tyin:(type#type)list),(s:term))) [15];
  qed by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),15;
  !(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
      (tyin:(type#type)list) (s:term) (t:term).
      (IS_CLASH:result->bool)
      ((INST_CORE':(term#term)list#(type#type)list#term->result)
      ((env:(term#term)list),(tyin:(type#type)list),(t:term)))
      ==> ~(IS_CLASH:result->bool)
           ((INST_CORE':(term#term)list#(type#type)list#term->result)
           ((env:(term#term)list),(tyin:(type#type)list),(s:term)))
      ==> (sizeof:term->num) (t:term) <=
          1 + (sizeof:term->num) (s:term) + (sizeof:term->num) (t:term) [16]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let s t be term;
    assume (IS_CLASH:result->bool)
           ((INST_CORE':(term#term)list#(type#type)list#term->result)
           ((env:(term#term)list),(tyin:(type#type)list),(t:term))) [17];
    assume ~(IS_CLASH:result->bool)
            ((INST_CORE':(term#term)list#(type#type)list#term->result)
            ((env:(term#term)list),(tyin:(type#type)list),(s:term))) [18];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),18,17;
  !(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
      (tyin:(type#type)list) (s:term) (t:term).
      ~(IS_CLASH:result->bool)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((env:(term#term)list),(tyin:(type#type)list),(t:term)))
      ==> ~(IS_CLASH:result->bool)
           ((INST_CORE':(term#term)list#(type#type)list#term->result)
           ((env:(term#term)list),(tyin:(type#type)list),(s:term)))
      ==> (sizeof:term->num) (t:term) <
          1 + (sizeof:term->num) (s:term) + (sizeof:term->num) (t:term) [19]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let s t be term;
    assume ~(IS_CLASH:result->bool)
            ((INST_CORE':(term#term)list#(type#type)list#term->result)
            ((env:(term#term)list),(tyin:(type#type)list),(t:term))) [20];
    assume ~(IS_CLASH:result->bool)
            ((INST_CORE':(term#term)list#(type#type)list#term->result)
            ((env:(term#term)list),(tyin:(type#type)list),(s:term))) [21];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),21,20;
  !(INST_CORE':(term#term)list#(type#type)list#term->result) (env:(term#term)list) 
      (tyin:(type#type)list) (s:term) (t:term).
      ~(IS_CLASH:result->bool)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((env:(term#term)list),(tyin:(type#type)list),(t:term)))
      ==> ~(IS_CLASH:result->bool)
           ((INST_CORE':(term#term)list#(type#type)list#term->result)
           ((env:(term#term)list),(tyin:(type#type)list),(s:term)))
      ==> (sizeof:term->num) (s:term) <
          1 + (sizeof:term->num) (s:term) + (sizeof:term->num) (t:term) [22]
  proof
    let INST_CORE' be (term#term)list#(type#type)list#term->result;
    let env be (term#term)list;
    let tyin be (type#type)list;
    let s t be term;
    assume ~(IS_CLASH:result->bool)
            ((INST_CORE':(term#term)list#(type#type)list#term->result)
            ((env:(term#term)list),(tyin:(type#type)list),(t:term))) [23];
    assume ~(IS_CLASH:result->bool)
            ((INST_CORE':(term#term)list#(type#type)list#term->result)
            ((env:(term#term)list),(tyin:(type#type)list),(s:term))) [24];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),24,23;
  !(t:term).
      (sizeof:term->num) (t:term) < 2 + (sizeof:term->num) (t:term) [25]
  proof
    let t be term;
  qed from ARITH_TAC;
  !(s:term) (t:term).
      (sizeof:term->num) (s:term) <
      1 + (sizeof:term->num) (s:term) + (sizeof:term->num) (t:term) [26]
  proof
    let s t be term;
  qed from ARITH_TAC;
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (env:(term#term)list) (tyin:(type#type)list) (x:(char)list) 
       (ty:type) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (env:(term#term)list) (tyin:(type#type)list) (x:(char)list) 
       (ty:type) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (env:(term#term)list) (tyin:(type#type)list) (x:(char)list) 
       (ty:type) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (env:(term#term)list) (tyin:(type#type)list) (x:(char)list) 
       (ty:type) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (s:term) (env:(term#term)list) (tyin:(type#type)list) (t:term).
       (IS_CLASH:result->bool)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((env:(term#term)list),(tyin:(type#type)list),(s:term)))
       ==> (sizeof:term->num) (s:term) <=
           1 +
           (sizeof:term->num) (s:term) +
           (sizeof:term->num) (t:term)) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (s:term) (env:(term#term)list) (tyin:(type#type)list) (t:term).
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(s:term)))
       ==> (sizeof:term->num) (t:term) <
           1 +
           (sizeof:term->num) (s:term) +
           (sizeof:term->num) (t:term)) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (s:term) (env:(term#term)list) (tyin:(type#type)list) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (s:term) (env:(term#term)list) (tyin:(type#type)list) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (s:term) (env:(term#term)list) (tyin:(type#type)list) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (env:(term#term)list) (tyin:(type#type)list) (x:(char)list) 
       (ty:type) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (env:(term#term)list) (tyin:(type#type)list) (x:(char)list) 
       (ty:type) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (env:(term#term)list) (tyin:(type#type)list) (x:(char)list) 
       (ty:type) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (env:(term#term)list) (tyin:(type#type)list) (x:(char)list) 
       (ty:type) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (env:(term#term)list) (tyin:(type#type)list) (x:(char)list) 
       (ty:type) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (s:term) (env:(term#term)list) (tyin:(type#type)list) (t:term).
       (IS_CLASH:result->bool)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((env:(term#term)list),(tyin:(type#type)list),(s:term)))
       ==> (sizeof:term->num) (s:term) <=
           (sizeof:term->num)
           ((Comb:term->term->term) (s:term) (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (s:term) (env:(term#term)list) (tyin:(type#type)list) (t:term).
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(s:term)))
       ==> (sizeof:term->num) (t:term) <
           (sizeof:term->num)
           ((Comb:term->term->term) (s:term) (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (s:term) (env:(term#term)list) (tyin:(type#type)list) (t:term).
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(s:term))) /\
       (IS_CLASH:result->bool)
       ((INST_CORE':(term#term)list#(type#type)list#term->result)
       ((env:(term#term)list),(tyin:(type#type)list),(t:term)))
       ==> (sizeof:term->num) (t:term) <=
           (sizeof:term->num)
           ((Comb:term->term->term) (s:term) (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (s:term) (env:(term#term)list) (tyin:(type#type)list) (t:term).
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(s:term))) /\
       ~(IS_CLASH:result->bool)
        ((INST_CORE':(term#term)list#(type#type)list#term->result)
        ((env:(term#term)list),(tyin:(type#type)list),(t:term)))
       ==> (sizeof:term->num) (t:term) <
           (sizeof:term->num)
           ((Comb:term->term->term) (s:term) (t:term))) /\
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (s:term) (env:(term#term)list) (tyin:(type#type)list) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (env:(term#term)list) (tyin:(type#type)list) (x:(char)list) 
       (ty:type) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (env:(term#term)list) (tyin:(type#type)list) (x:(char)list) 
       (ty:type) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (env:(term#term)list) (tyin:(type#type)list) (x:(char)list) 
       (ty:type) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (env:(term#term)list) (tyin:(type#type)list) (x:(char)list) 
       (ty:type) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (env:(term#term)list) (tyin:(type#type)list) (x:(char)list) 
       (ty:type) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (s:term) (env:(term#term)list) (tyin:(type#type)list) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (s:term) (env:(term#term)list) (tyin:(type#type)list) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (s:term) (env:(term#term)list) (tyin:(type#type)list) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (s:term) (env:(term#term)list) (tyin:(type#type)list) (t:term).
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
  (!(INST_CORE':(term#term)list#(type#type)list#term->result) 
       (s:term) (env:(term#term)list) (tyin:(type#type)list) (t:term).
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
  (!(env:(term#term)list) (tyin:(type#type)list) (x:(char)list) 
       (ty:type) (t:term).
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
  ("@binding:Model/syntax.ml:610:4:NOT_IS_RESULT:0", {miz|!(r:result).
    ~(IS_RESULT:result->bool) (r:result) =
    (IS_CLASH:result->bool) (r:result) [1]
proof
  (!(a:term).
       ~(IS_RESULT:result->bool) ((Clash:term->result) (a:term)) =
       (IS_CLASH:result->bool) ((Clash:term->result) (a:term))) /\
  (!(a:term).
       ~(IS_RESULT:result->bool) ((Result:term->result) (a:term)) =
       (IS_CLASH:result->bool) ((Result:term->result) (a:term))) [2]
    by REWRITE_TAC [IS_RESULT; IS_CLASH];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC result_INDUCT),2;
|miz}));;

let letlemma = Miz3_inline.prove
 (`(let x = t in P x) = P t`,
  ("@binding:Model/syntax.ml:614:4:letlemma:0", {miz|parameter P be ?176323->?176318;
parameter t be ?176323;
(let (x:?176323) = (t:?176323) in (P:?176323->?176318) (x:?176323)) =
(P:?176323->?176318) (t:?176323) [1] by REWRITE_TAC [LET_DEF; LET_END_DEF];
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
